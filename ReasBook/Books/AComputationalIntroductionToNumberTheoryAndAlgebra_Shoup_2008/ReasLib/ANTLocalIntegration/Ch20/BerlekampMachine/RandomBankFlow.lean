/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankExit
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankSafety
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

theorem Coupled.weaken {A B : Type*} {R S : A → B → Prop} {p : PMF A} {q : PMF B}
    (h : Coupled R p q) (change : ∀ a∈p.support,∀ b∈q.support,R a b → S a b) : Coupled S p q := by
  obtain ⟨J,x,y,rel⟩:=h
  refine ⟨J,x,y,?_⟩
  intro z hz
  apply change z.1 _ z.2 _ (rel z hz)
  · rw [←x,PMF.support_map];exact ⟨z,hz,rfl⟩
  · rw [←y,PMF.support_map];exact ⟨z,hz,rfl⟩

def StageRel {F : Type*} [Field F] (P : Program) (spec : FieldRAM.Output F → Prop)
    (e r cap offset budget space : ℕ) (kn : ℕ → ℕ) (kf : ℕ → F)
    (a b : State F × ℕ) : Prop :=
  (a.1.status=.running ∧ BankPair e r cap offset kn kf a b) ∨
  (a.1.status=.done ∧ b.2=offset+a.2 ∧ EndPath P spec (a.1.fieldOps+budget) space b.1)

theorem composite_prefix_reachable {F : Type*} [Field F] [Fintype F] (body P : Program)
    (spec : FieldRAM.Output F → Prop) {e r cap offset budget space : ℕ}
    {kn : ℕ → ℕ} {kf : ℕ → F} (s t : State F × ℕ)
    (loc : Placed P e (randomBank e r body)) (start : s.1.status=.running)
    (enc : BankPair e r cap offset kn kf s t)
    (safe : ∀ n z,z∈(continueCountedKernel body n s).support → z.1.status≠.fault)
    (post : ∀ n a,a∈(continueCountedKernel body n s).support → a.1.status=.done →
        ∀ b,b∈(continueCountedKernel P (4*n) t).support → BankPair e r cap offset kn kf a b → EndPath P spec (a.1.fieldOps+budget) space b.1)
    (fuel : ℕ) :
    Coupled (StageRel P spec e r cap offset budget space kn kf)
      (continueCountedKernel body fuel s) (continueCountedKernel P (4*fuel) t) := by
  induction fuel with
  | zero => exact coupled_pure (Or.inl ⟨start,enc⟩)
  | succ n ih =>
    rw [Nat.mul_succ,continuation_succ_right,continuation_add]
    refine coupled_bind ih _ _ (fun a ha b hb related ↦ ?_)
    have later (z) (hz : z∈(countedRandomStep body a).support) :
        z∈(continueCountedKernel body (n+1) s).support := by
      rw [continuation_succ_right]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨a,ha,hz⟩
    rcases related with ⟨live,corr⟩|⟨done,hd,tail⟩
    · have link := random_bank_step body P loc corr live (fun z hz ↦ safe _ z (later z hz))
      apply link.weaken
      intro u hu v hv pair
      have hreal : v∈(continueCountedKernel P (4*(n+1)) t).support := by
        rw [Nat.mul_succ,continuation_add]
        exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨b,hb,hv⟩
      have clean := safe _ u (later u hu)
      cases status : u.1.status with
      | running => exact .inl ⟨status,pair⟩
      | done => exact .inr ⟨status,pair.2,post _ u (later u hu) status v hreal pair⟩
      | fault => contradiction
    · obtain ⟨v,ran,ok⟩:=tail.observe 4 b.2
      have absorb : countedRandomStep body a=PMF.pure a := by
        rcases a with ⟨a,m⟩
        change a.status=.done at done
        simp [countedRandomStep,RandomFieldRAM.step,done,PMF.pure_map]
      rw [absorb,show continueCountedKernel P 4 b=PMF.pure (v,b.2) from ran]
      exact coupled_pure (.inr ⟨done,hd,ok⟩)

theorem composite_prefix {F : Type*} [Field F] [Fintype F] (body P : Program)
    (spec : FieldRAM.Output F → Prop) {e r cap offset budget space : ℕ}
    {kn : ℕ → ℕ} {kf : ℕ → F} (s t : State F × ℕ)
    (loc : Placed P e (randomBank e r body)) (start : s.1.status=.running)
    (enc : BankPair e r cap offset kn kf s t)
    (safe : ∀ n z,z∈(continueCountedKernel body n s).support → z.1.status≠.fault)
    (post : ∀ n a,a∈(continueCountedKernel body n s).support → a.1.status=.done →
        ∀ b,BankPair e r cap offset kn kf a b → EndPath P spec (a.1.fieldOps+budget) space b.1)
    (fuel : ℕ) :
    Coupled (StageRel P spec e r cap offset budget space kn kf)
      (continueCountedKernel body fuel s) (continueCountedKernel P (4*fuel) t) :=
  composite_prefix_reachable body P spec s t loc start enc safe (fun n a ha done b _ h ↦ post n a ha done b h) fuel

theorem Coupled.mean_le {A B : Type*} {R : A → B → Prop} {p : PMF A} {q : PMF B}
    (h : Coupled R p q) (f : A → ℝ≥0∞) (g : B → ℝ≥0∞)
    (bound : ∀ a∈p.support,∀ b∈q.support,R a b → g b≤f a) : mean q g≤mean p f := by
  obtain ⟨J,x,y,rel⟩:=h
  rw [←x,←y,mean_map,mean_map]
  apply mean_mono_support
  intro z hz
  apply bound z.1 _ z.2 _ (rel z hz)
  · rw [←x,PMF.support_map];exact ⟨z,hz,rfl⟩
  · rw [←y,PMF.support_map];exact ⟨z,hz,rfl⟩

theorem Coupled.find_left {A B : Type*} {R : A → B → Prop} {p : PMF A} {q : PMF B}
    (h : Coupled R p q) {b : B} (hb : b∈q.support) : ∃ a∈p.support,R a b := by
  obtain ⟨J,x,y,rel⟩:=h
  rw [←y,PMF.support_map] at hb
  obtain ⟨z,hz,rfl⟩:=hb
  exact ⟨z.1,by rw [←x,PMF.support_map];exact ⟨z,hz,rfl⟩,rel z hz⟩

end ANTLocal.Ch20.Berlekamp.Handoff
