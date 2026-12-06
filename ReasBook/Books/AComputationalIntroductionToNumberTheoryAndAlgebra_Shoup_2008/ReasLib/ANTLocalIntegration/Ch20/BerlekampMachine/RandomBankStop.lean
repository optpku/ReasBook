/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.RandomBankDet
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.Shadow
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation EDFMachine ANTLocal.Ch19 Proposal Proposal.TrialAccounting Proposal.RejectionLoop

/-- An observer of one invocation freezes the resume state. A different
caller may run the next phase after observing that return. -/
noncomputable def untilReturn {F : Type*} [Field F] [Fintype F] (P : Program) (ret : ℕ)
    (s : State F × ℕ) := if s.1.pc=ret then PMF.pure s else continueCountedKernel P 4 s

theorem stopped_bank {F : Type*} [Field F] [Fintype F] (body P : Program) {e r cap off : ℕ}
    {kn : ℕ → ℕ} {kf : ℕ → F} (s t : State F × ℕ)
    (loc : Placed P e (randomBank e r body))
    (disjoint : ∀ j<body.length,phasePc e j≠r) (enc : BankPair e r cap off kn kf s t)
    (safe : ∀ n z,z∈(continueCountedKernel body n s).support → z.1.status≠.fault)
    (fuel : ℕ) :
    Coupled (BankPair e r cap off kn kf) (continueCountedKernel body fuel s)
      (runPrefix (untilReturn P r) fuel t) := by
  induction fuel with
  | zero => exact coupled_pure enc
  | succ n ih =>
    rw [continuation_succ_right,prefix_succ]
    refine coupled_bind ih _ _ (fun a ha b _ corr ↦ ?_)
    have next (z) (hz : z∈(countedRandomStep body a).support) : z.1.status≠.fault := by
      apply safe (n+1) z
      rw [continuation_succ_right]
      exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨a,ha,hz⟩
    rcases a with ⟨a,m⟩;rcases b with ⟨b,k⟩
    by_cases live : a.status=.running
    · have site : a.pc<body.length := by
        by_contra! overflow
        have atPC : body[a.pc]?=none := List.getElem?_eq_none overflow
        have law : countedRandomStep body (a,m)=PMF.pure (FieldRAM.step (RandomFieldRAM.deterministicCode body) a,m) := by
          simp [countedRandomStep,RandomFieldRAM.step,live,atPC,PMF.pure_map]
        exact next (FieldRAM.step (RandomFieldRAM.deterministicCode body) a,m) (by rw [law];simp) (by simp [FieldRAM.step,live,RandomFieldRAM.deterministicCode,List.getElem?_map,atPC])
      have pc : b.pc=phasePc e a.pc := by simpa [live] using corr.1.pc
      have away : b.pc≠r:=pc ▸ disjoint a.pc site
      rw [untilReturn,if_neg away]
      exact random_bank_step body P loc corr live next
    · have clean:=safe n (a,m) ha
      have done : a.status=.done := by
        cases st : a.status <;> first | rfl | contradiction | exact False.elim (clean st)
      have pc : b.pc=r := by simpa [done] using corr.1.pc
      have absorb : countedRandomStep body (a,m)=PMF.pure (a,m) := by
        simp [countedRandomStep,RandomFieldRAM.step,live,PMF.pure_map]
      rw [untilReturn,if_pos pc,absorb]
      exact coupled_pure corr

def charged {F : Type*} (ops draws : ℕ) (s : State F × ℕ) : State F × ℕ :=
  (withPriorCharge ops s.1,draws+s.2)

theorem counted_step_charged {F : Type*} [Field F] [Fintype F] (P : Program) (ops draws : ℕ)
    (s : State F × ℕ) : countedRandomStep P (charged ops draws s)=(countedRandomStep P s).map (charged ops draws) := by
  rcases s with ⟨s,k⟩
  by_cases go : s.status=.running
  · cases fr : P[s.pc]? with
    | none =>
      have step := step_prior_charge (RandomFieldRAM.deterministicCode P) s ops
      simpa [charged,countedRandomStep,RandomFieldRAM.step,withPriorCharge,go,fr,PMF.pure_map] using
        congrArg (fun z ↦ PMF.pure (z,draws+k)) step
    | some op =>
      cases op with
      | deterministic op =>
        have fr' : P[(withPriorCharge ops s).pc]?=some (det op) := fr
        rw [counted_det s k fr,PMF.pure_map]
        change countedRandomStep P (withPriorCharge ops s,draws+k)=_
        rw [counted_det _ _ fr',step_prior_charge]; rfl
      | uniform a =>
        simp [charged,countedRandomStep,RandomFieldRAM.step,withPriorCharge,go,fr,PMF.map_comp,
          Function.comp_def,FieldRAM.nextField,FieldRAM.touch,Nat.add_assoc]
  · simp [charged,countedRandomStep,RandomFieldRAM.step,withPriorCharge,go,PMF.pure_map]

theorem counted_prefix_charged {F : Type*} [Field F] [Fintype F] (P : Program) (ops draws : ℕ)
    (s : State F × ℕ) (n : ℕ) : continueCountedKernel P n (charged ops draws s)=
      (continueCountedKernel P n s).map (charged ops draws) := by
  induction n with
  | zero => exact (PMF.pure_map _ _).symm
  | succ n ih =>
    rw [continuation_succ_right,ih,PMF.bind_map,continuation_succ_right,PMF.map_bind]
    apply congrArg
    funext q
    exact counted_step_charged P ops draws q

end ANTLocal.Ch20.Berlekamp.Handoff
