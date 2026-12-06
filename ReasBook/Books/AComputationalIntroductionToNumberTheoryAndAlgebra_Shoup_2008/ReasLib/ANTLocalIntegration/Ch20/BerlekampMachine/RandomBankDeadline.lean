/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankFlow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

theorem physical_finite {F : Type*} [Field F] [Fintype F] (P : Program) (n : ℕ) (t : State F × ℕ) :
    (continueCountedKernel P n t).support.Finite := by
  induction n with
  | zero => change (PMF.pure t).support.Finite; simp
  | succ j ih =>
    rw [continuation_succ_right,PMF.support_bind]
    apply ih.biUnion
    rintro ⟨s,k⟩ _
    rw [countedRandomStep,PMF.support_map]
    apply Set.Finite.image
    by_cases go : s.status=.running
    · cases atPC : P[s.pc]? with
      | none => simp [RandomFieldRAM.step,go,atPC]
      | some op => cases op with
        | deterministic op => simp [RandomFieldRAM.step,go,atPC]
        | uniform addr => simpa [RandomFieldRAM.step,go,atPC,PMF.support_map] using
            ((Set.univ : Set F).toFinite.image (fun x ↦ FieldRAM.nextField s (s.naturals addr) x [] 0))
    · simp [RandomFieldRAM.step,go]

def HasExit {F : Type*} [Field F] (P : Program) (s : State F) : Prop :=
  ∃ n z, DetPath P s z n ∧ z.status=.done

/-- All resolvable tails in a fixed finite observation have one common
deadline, even though no such deadline is assumed for the whole input law. -/
theorem terminal_deadline {F : Type*} [Field F] [Fintype F] (P : Program) (law : PMF (State F × ℕ))
    (finite : law.support.Finite) : ∃ N,∀ z∈law.support,HasExit P z.1 →
       mean (continueCountedKernel P N z) (statusValue .done)=1 := by
  classical
  let duration (z : State F × ℕ) := if h : HasExit P z.1 then Classical.choose h else 0
  obtain ⟨N,bound⟩ := (finite.image duration).bddAbove
  refine ⟨N,?_⟩
  rintro ⟨s,draws⟩ hs done
  obtain ⟨z,path,stop⟩:=Classical.choose_spec done
  have le : duration (s,draws)≤N := bound ⟨(s,draws),hs,rfl⟩
  rw [show duration (s,draws)=Classical.choose done from dif_pos done] at le
  rw [terminal_within path stop draws N le,mean_pure]
  simp [statusValue,stop]

theorem Coupled.mean_ge {A B : Type*} {R : A → B → Prop} {p : PMF A} {q : PMF B}
    (h : Coupled R p q) (f : A → ℝ≥0∞) (g : B → ℝ≥0∞)
    (bound : ∀ a b,R a b → f a≤g b) : mean p f≤mean q g := by
  obtain ⟨J,x,y,rel⟩:=h
  rw [←x,←y,mean_map,mean_map]
  exact mean_mono_support J fun z hz ↦ bound z.1 z.2 (rel z hz)

theorem deadline_mass {F : Type*} [Field F] [Fintype F] (P : Program) (s : State F × ℕ)
    (idx : ℕ) (p : PMF (State F × ℕ)) (spec : FieldRAM.Output F → Prop)
    {e r cap off budget space : ℕ} {kn : ℕ → ℕ} {kf : ℕ → F}
    (joint : Coupled (StageRel P spec e r cap off budget space kn kf) p (continueCountedKernel P idx s)) :
    ∃ N, mean p (statusValue .done) ≤ mean (continueCountedKernel P (idx+N) s) (statusValue .done) := by
  classical
  let q:=continueCountedKernel P idx s
  let mark (z : State F × ℕ) : ℝ≥0∞ := if HasExit P z.1 then 1 else 0
  obtain ⟨N,deadline⟩:=terminal_deadline P q (physical_finite P idx s)
  refine ⟨N,?_⟩
  rw [continuation_add,mean_bind]
  calc
    _ ≤ mean q mark := by
      apply joint.mean_ge
      intro a b rel
      rcases rel with ⟨run,_⟩|⟨stop,_,tail⟩
      · simp [statusValue,run]
      · obtain ⟨n,z,path,halt,_⟩:=tail.finish
        simp [statusValue,stop,mark,show HasExit P b.1 from ⟨n,z,path,halt⟩]
    _ ≤ _ := by
      apply mean_mono_support
      intro b hb
      by_cases ok : HasExit P b.1
      · rw [deadline b hb ok];simp [mark,ok]
      · simp [mark,ok]

end ANTLocal.Ch20.Berlekamp.Handoff
