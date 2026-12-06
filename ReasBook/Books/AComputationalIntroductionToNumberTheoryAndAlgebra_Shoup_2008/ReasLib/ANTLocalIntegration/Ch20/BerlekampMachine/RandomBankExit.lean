/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankDet
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine EDFAccounting ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop
open scoped ENNReal

theorem done_absorbs {F : Type*} [Field F] [Fintype F] (P : Program) (s : State F × ℕ)
    (h : s.1.status=.done) (n : ℕ) : continueCountedKernel P n s=PMF.pure s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [continuation_succ_right,ih,PMF.pure_bind]
    rcases s with ⟨s,d⟩
    change s.status=.done at h
    simp [countedRandomStep,RandomFieldRAM.step,h,PMF.pure_map]

/-- The suffix may take arbitrary time depending on the particular result.
Every finite observation sees a unique intermediate state and a residual
deterministic path to exactly the same final state. -/
theorem terminal_path_observe {F : Type*} [Field F] [Fintype F] {P : Program} {s z : State F} {n : ℕ}
    (path : DetPath P s z n) (stop : z.status=.done) (draws time : ℕ) :
    ∃ b k, continueCountedKernel P time (s,draws)=PMF.pure (b,draws) ∧ DetPath P b z k := by
  induction time generalizing s n with
  | zero => exact ⟨s,n,rfl,path⟩
  | succ j ih =>
    cases path with
    | nil => exact ⟨z,0,done_absorbs P (z,draws) stop _,.nil _⟩
    | @cons a b _ m op fetch tick rest =>
      obtain ⟨v,k,run,tail⟩:=ih rest
      refine ⟨v,k,?_,tail⟩
      rw [continuation_succ_left,counted_det _ draws fetch,tick,PMF.pure_bind,run]

theorem terminal_within {F : Type*} [Field F] [Fintype F] {P : Program} {s z : State F} {n : ℕ}
    (path : DetPath P s z n) (stop : z.status=.done) (draws t : ℕ) (le : n≤t) :
    continueCountedKernel P t (s,draws)=PMF.pure (z,draws) := by
  rw [show t=n+(t-n) by omega,continuation_add,path.counted,PMF.pure_bind,done_absorbs P _ stop]

theorem path_space_cost {F : Type*} [Field F] [Fintype F] {P : Program} {s z : State F} {n : ℕ}
    (path : DetPath P s z n) : s.fieldSpace≤z.fieldSpace ∧ s.fieldOps≤z.fieldOps := by
  induction path with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | @cons a b c n op fetch tick tail ih =>
    have inStep : (b,0)∈(countedRandomStep P (a,0)).support := by
      rw [counted_det a 0 fetch,tick];simp
    have resource:=counted_step_resources P _ _ inStep
    exact ⟨resource.1.trans ih.1,(show a.fieldOps≤b.fieldOps from by simpa [totalFieldOperations] using resource.2).trans ih.2⟩

structure EndPath {F : Type*} [Field F] (P : Program) (spec : FieldRAM.Output F → Prop)
    (maxCost maxSpace : ℕ) (s : State F) : Prop where
  finish : ∃ n z, DetPath P s z n ∧ z.status=.done ∧ spec (FieldRAM.readOutput z) ∧
    z.fieldOps≤maxCost ∧ z.fieldSpace≤maxSpace

theorem EndPath.observe {F : Type*} [Field F] [Fintype F] {P : Program} {spec : FieldRAM.Output F → Prop}
    {cost space : ℕ} {s : State F} (h : EndPath P spec cost space s) (time draws : ℕ) :
    ∃ v, continueCountedKernel P time (s,draws)=PMF.pure (v,draws) ∧ EndPath P spec cost space v := by
  obtain ⟨n,z,ran,done,good,hc,hs⟩:=h.finish
  obtain ⟨v,k,obs,next⟩:=terminal_path_observe ran done draws time
  exact ⟨v,obs,⟨k,z,next,done,good,hc,hs⟩⟩

theorem EndPath.bounds {F : Type*} [Field F] [Fintype F] {P : Program} {spec : FieldRAM.Output F → Prop}
    {cost space : ℕ} {s : State F} (h : EndPath P spec cost space s) :
    s.fieldOps ≤ cost ∧ s.fieldSpace≤space ∧ (s.status=.done → spec (FieldRAM.readOutput s)) := by
  obtain ⟨n,z,path,done,good,hc,hs⟩:=h.finish
  have bound:=path_space_cost path
  refine ⟨bound.2.trans hc,bound.1.trans hs,?_⟩
  intro stopped
  have eq : (PMF.pure (s,0):PMF (State F × ℕ))=PMF.pure (z,0) :=
    (done_absorbs P (s,0) stopped n).symm.trans (path.counted 0)
  have both : (s,0)∈(PMF.pure (z,0):PMF (State F × ℕ)).support := by rw [←eq];simp
  have same : s=z := congrArg Prod.fst (show (s,0)=(z,0) from by simpa using both)
  exact same ▸ good

end ANTLocal.Ch20.Berlekamp.Handoff
