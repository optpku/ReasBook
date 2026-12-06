/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EDFOutput
import Mathlib.Data.List.GetD

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation ANTLocal.Ch19
open ANTLocal.Ch20.Proposal
open ANTLocal.Ch20.Proposal.TrialAccounting

abbrev State := FieldRAM.State
abbrev Program := RandomFieldRAM.Program
abbrev Instr := FieldRAM.Instr

def det (op : Instr) : RandomFieldRAM.Instr := .deterministic op
def deterministic (xs : List Instr) : Program := xs.map det

def Placed (P : Program) (pc : ℕ) (xs : Program) : Prop :=
  ∀ i < xs.length, P[pc+i]?=xs[i]?

theorem placed_append {P : Program} {pc : ℕ} {xs ys : Program}
    (h : Placed P pc (xs++ys)) : Placed P pc xs ∧ Placed P (pc+xs.length) ys := by
  constructor
  · intro i hi
    simpa only [List.getElem?_append_left hi] using h i (by simp;omega)
  · intro i hi
    have fit : xs.length+i < (xs++ys).length := by simp;omega
    simpa only [List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,Nat.add_assoc] using h (xs.length+i) fit

theorem det_fetch {P : Program} {pc : ℕ} {op : Instr}
    (h : P[pc]?=some (det op)) :
    (RandomFieldRAM.deterministicCode P)[pc]?=some op := by
  simp [RandomFieldRAM.deterministicCode,List.getElem?_map,h,det]

theorem counted_det {F : Type*} [Field F] [Fintype F] {P : Program}
    (s : State F) (d : ℕ) {op : Instr} (h : P[s.pc]?=some (det op)) :
    countedRandomStep P (s,d) =
      PMF.pure (FieldRAM.step (RandomFieldRAM.deterministicCode P) s,d) := by
  classical
  by_cases go : s.status=.running
  · simp [countedRandomStep,RandomFieldRAM.step,go,h,det,PMF.pure_map]
  · simp [countedRandomStep,RandomFieldRAM.step,FieldRAM.step,go,PMF.pure_map]

/-- A deterministic path with exact physical instruction fetches, suitable
for embedding into a randomized tape without charging any draws. -/
inductive DetPath {F : Type*} [Field F] (P : Program) : State F → State F → ℕ → Prop where
  | nil (s : State F) : DetPath P s s 0
  | cons {s m z : State F} {n : ℕ} {op : Instr} (fetch : P[s.pc]?=some (det op))
      (tick : FieldRAM.step (RandomFieldRAM.deterministicCode P) s=m)
      (rest : DetPath P m z n) : DetPath P s z (n+1)

theorem DetPath.one {F : Type*} [Field F] {P : Program} {s z : State F} {op : Instr}
    (fetch : P[s.pc]?=some (det op)) (tick : FieldRAM.step (RandomFieldRAM.deterministicCode P) s=z) :
    DetPath P s z 1 := .cons fetch tick (.nil z)

theorem DetPath.trans {F : Type*} [Field F] {P : Program} {s m z : State F} {a b : ℕ}
    (first : DetPath P s m a) (rest : DetPath P m z b) :
    DetPath P s z (a+b) := by
  induction first with
  | nil s => simpa using rest
  | cons fetch tick path ih =>
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using DetPath.cons fetch tick (ih rest)

theorem continuation_succ_right {F : Type*} [Field F] [Fintype F] (P : Program)
    (s : State F × ℕ) (n : ℕ) :
    continueCountedKernel P (n+1) s =
      (continueCountedKernel P n s).bind (countedRandomStep P) := by
  unfold continueCountedKernel
  exact Function.iterate_succ_apply' _ _ _

theorem continuation_succ_left {F : Type*} [Field F] [Fintype F] (P : Program)
    (s : State F × ℕ) (n : ℕ) :
    continueCountedKernel P (n+1) s =
      (countedRandomStep P s).bind (continueCountedKernel P n) := by
  induction n with
  | zero =>
    rw [continuation_succ_right]
    change (PMF.pure s).bind (countedRandomStep P) = (countedRandomStep P s).bind PMF.pure
    simp only [PMF.pure_bind,PMF.bind_pure]
  | succ n ih =>
    rw [continuation_succ_right,ih,PMF.bind_bind]
    congr 1
    funext v
    exact (continuation_succ_right P v n).symm

theorem DetPath.counted {F : Type*} [Field F] [Fintype F] {P : Program}
    {s z : State F} {ticks : ℕ} (path : DetPath P s z ticks) (draws : ℕ) :
    continueCountedKernel P ticks (s,draws) = PMF.pure (z,draws) := by
  induction path with
  | nil => simp [continueCountedKernel]
  | cons fetch tick rest ih =>
    rw [continuation_succ_left,counted_det _ _ fetch,tick,PMF.pure_bind]
    exact ih

theorem placed_det {P : Program} {entry i : ℕ} {xs : List Instr} {op : Instr}
    (h : Placed P entry (deterministic xs))
    (has : xs[i]?=some op) : P[entry+i]?=some (det op) := by
  have small : i<xs.length := by
    by_contra not_
    rw [List.getElem?_eq_none (by omega)] at has
    contradiction
  simpa [deterministic,List.getElem?_map,has] using h i (by simpa [deterministic] using small)

end ANTLocal.Ch20.EDFMachine
end
