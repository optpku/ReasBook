/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.BerlekampMachine.Refined
import Mathlib.Tactic
@[expose] public section
namespace ANTLocal.Ch20.Berlekamp.Handoff
open ANTLocal.Computation ANTLocal.Ch19 ANTLocal.Ch20.EDFMachine
open ANTLocal.Ch20.Proposal ANTLocal.Ch20.Proposal.TrialAccounting
open ANTLocal.Ch20.Berlekamp.B2Machine
open scoped ENNReal
set_option maxRecDepth 30000

def instructionTargets (pc : ℕ) : RandomFieldRAM.Instr → List ℕ
  | .uniform _ => [pc+1]
  | .deterministic (.branchNatEq _ _ y n) | .deterministic (.branchNatLt _ _ y n)
  | .deterministic (.branchFieldZero _ y n) => [y,n]
  | .deterministic (.jump j) => [j]
  | .deterministic .halt => []
  | _ => [pc+1]

def closedTargets (lo hi pc : ℕ) : Program → Bool
  | [] => true
  | op::tail => (decide (pc<lo) || (instructionTargets pc op).all (fun j => decide (lo  ≤  j ∧ j<hi))) && closedTargets lo hi (pc+1) tail

private theorem closedTargets_spec (lo hi pc : ℕ) (cs : Program)
    (checked : closedTargets lo hi pc cs=true) :
    ∀ (i : Fin cs.length),lo  ≤  pc+i.val →
      ∀ j  ∈  instructionTargets (pc+i.val) (cs.get i),lo  ≤  j ∧ j<hi := by
  induction cs generalizing pc with
  | nil => intro i;exact Fin.elim0 i
  | cons op tail ih =>
    simp only [closedTargets,Bool.and_eq_true] at checked
    intro i low
    rcases i with ⟨i,bound⟩
    cases i with
    | zero =>
      have atpc : lo  ≤  pc := by simpa using low
      have targets : (instructionTargets pc op).all (fun j => decide (lo  ≤  j ∧ j<hi))=true := by
        simpa [Nat.not_lt.mpr atpc] using checked.1
      simpa only [List.get_eq_getElem,List.getElem_cons_zero,Nat.add_zero,decide_eq_true_eq] using
        (List.all_eq_true.mp targets)
    | succ i =>
      have inside : i<tail.length := by simpa using bound
      simpa only [List.get_eq_getElem,List.getElem_cons_succ,Nat.add_succ,Nat.succ_add,Nat.add_zero] using
        ih (pc+1) checked.2 ⟨i,inside⟩ (by change lo ≤ pc+(i+1) at low;change lo ≤ pc+1+i;omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
theorem b2_closed : ∀ i : Fin b2Tape.length, 85   ≤   i.val →
    ∀ j   ∈   instructionTargets i.val (b2Tape.get i),85   ≤   j ∧ j<b2Tape.length := by
  have checked : closedTargets 85 b2Tape.length 0 b2Tape=true := by decide
  simpa only [Nat.zero_add] using closedTargets_spec 85 b2Tape.length 0 b2Tape checked

def Safe {F : Type*} (s : FieldRAM.State F) : Prop :=
  s.status   ≠   .running ∨ (85   ≤   s.pc ∧ s.pc<b2Tape.length)

private theorem counted_step_eq {F : Type*} [Field F] [Fintype F]
    (P Q : Program) (s : FieldRAM.State F × ℕ)
    (same : P[s.1.pc]?=Q[s.1.pc]?) : countedRandomStep P s=countedRandomStep Q s := by
  classical
  simp only [countedRandomStep,RandomFieldRAM.step]
  rw [same]
  congr 2
  split <;> try rfl
  all_goals simp_all [FieldRAM.step,RandomFieldRAM.deterministicCode,List.getElem?_map]

private theorem step_safe {F : Type*} [Field F] [Fintype F]
    (s z : FieldRAM.State F × ℕ) (h : Safe s.1)
    (mem : z    ∈    (countedRandomStep b2Tape s).support) : Safe z.1 := by
  classical
  rcases h with stopped|⟨lower,upper⟩
  · have eq : countedRandomStep b2Tape s=PMF.pure s := by simp [countedRandomStep,RandomFieldRAM.step,stopped,PMF.pure_map]
    rw [eq,PMF.support_pure] at mem
    have zz : z=s := mem
    rw [zz];exact Or.inl stopped
  · by_cases stopped : s.1.status   ≠   .running
    · have eq : countedRandomStep b2Tape s=PMF.pure s := by simp [countedRandomStep,RandomFieldRAM.step,stopped,PMF.pure_map]
      rw [eq,PMF.support_pure] at mem
      have zz : z=s := mem
      rw [zz];exact Or.inl stopped
    have running : s.1.status=.running := not_ne_iff.mp stopped
    have edges:=b2_closed ⟨s.1.pc,upper⟩ lower
    generalize hop : b2Tape.get ⟨s.1.pc,upper⟩=op at edges
    have read : b2Tape[s.1.pc]?=some op := by rw [List.getElem?_eq_getElem upper];exact congrArg some hop
    cases op with
    | uniform addr =>
      simp only [countedRandomStep,RandomFieldRAM.step,running,ne_eq,not_true_eq_false,if_false,if_true,read,PMF.mem_support_map_iff] at mem
      obtain ⟨a,ha,za⟩:=mem
      obtain ⟨v,hv,av⟩:=ha
      rw [←za,←av]
      exact Or.inr (edges _ (by simp [instructionTargets,FieldRAM.nextField,FieldRAM.touch]))
    | deterministic op =>
      have eval : countedRandomStep b2Tape s=PMF.pure (FieldRAM.step (RandomFieldRAM.deterministicCode b2Tape) s.1,s.2) := by
        simp [countedRandomStep,RandomFieldRAM.step,running,read,PMF.pure_map]
      rw [eval,PMF.support_pure] at mem
      have zz : z=(FieldRAM.step (RandomFieldRAM.deterministicCode b2Tape) s.1,s.2) := mem
      subst z
      have get : (RandomFieldRAM.deterministicCode b2Tape)[s.1.pc]?=some op := by simp [RandomFieldRAM.deterministicCode,List.getElem?_map,read]
      cases op <;> simp_all [Safe,instructionTargets,FieldRAM.step,FieldRAM.nextNat,FieldRAM.nextField,FieldRAM.touch] <;> split_ifs <;> simp_all

/-- Counted execution is unchanged by replacing the tape outside the closed
B2 interval. Both the state and the number of draws have the same law. -/
theorem continuation_transfer {F : Type*} [Field F] [Fintype F]
    (P : Program) (agree : ∀ i,85   ≤   i → i<b2Tape.length → P[i]?=b2Tape[i]?)
    (n : ℕ) (s : FieldRAM.State F × ℕ) (safe : Safe s.1) :
    continueCountedKernel P n s=continueCountedKernel b2Tape n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [continuation_succ_left,continuation_succ_left]
    have first : countedRandomStep P s=countedRandomStep b2Tape s := by
      rcases safe with stopped|⟨lower,upper⟩
      · simp [countedRandomStep,RandomFieldRAM.step,stopped,PMF.pure_map]
      · exact counted_step_eq P b2Tape s (agree _ lower upper)
    rw [first]
    ext out : 1
    simp only [PMF.bind_apply]
    apply tsum_congr
    intro z
    by_cases hz : z ∈ (countedRandomStep b2Tape s).support
    · rw [ih z (step_safe s z safe hz)]
    · have zero : countedRandomStep b2Tape s z=0 := by simpa [PMF.mem_support_iff] using hz
      simp [zero]

theorem continuation_safe {F : Type*} [Field F] [Fintype F]
    (n : ℕ) (s z : FieldRAM.State F × ℕ) (safe : Safe s.1)
    (mem : z   ∈   (continueCountedKernel b2Tape n s).support) : Safe z.1 := by
  induction n generalizing s z with
  | zero =>
    change z   ∈   (PMF.pure s).support at mem
    rw [PMF.support_pure] at mem
    exact (show z=s from mem) ▸ safe
  | succ n ih =>
    rw [continuation_succ_left,PMF.mem_support_bind_iff] at mem
    obtain ⟨a,ha,hz⟩:=mem
    exact ih a z (step_safe s a safe ha) hz

noncomputable def transfer_round {F : Type*} [Field F] [Fintype F]
    (P : Program) (agree : ∀ i,85   ≤   i → i<b2Tape.length → P[i]?=b2Tape[i]?)
    {Ready : FieldRAM.State F × ℕ → Prop} {E obs : FieldRAM.State F × ℕ → ℝ≥0∞}
    (s : FieldRAM.State F × ℕ) (pc : s.1.pc=headAt)
    (old : EDFRound b2Tape Ready E obs s) : EDFRound P Ready E obs s := by
  have safe : Safe s.1 := Or.inr ⟨by rw [pc];decide,by rw [pc];decide⟩
  refine { old with sampleLaw:=?_, tailLaw:=?_ }
  · rw [continuation_transfer P agree _ s safe]
    exact old.sampleLaw
  · intro a ha
    have mem : old.atSample a   ∈   (continueCountedKernel b2Tape old.sampleTicks s).support := by
      rw [old.sampleLaw,PMF.support_map]
      exact ⟨a,ha,rfl⟩
    rw [continuation_transfer P agree _ _ (continuation_safe _ s _ safe mem)]
    exact old.tailLaw a ha
end ANTLocal.Ch20.Berlekamp.Handoff
