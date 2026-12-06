/-
Authors: Yankun Wang
-/

module
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch20.EDFPartitions
/-- The first n independent fair component splitting bits. -/
abbrev Prefix (r n : ℕ) := Fin n → Fin r → Bool
def SamePrefix {r n : ℕ} (a : Prefix r n) (i j : Fin r) : Prop := ∀ t, a t i=a t j
def Active {r n : ℕ} (a : Prefix r n) : Prop :=
  ∃ i j : Fin r, i ≠ j ∧ SamePrefix a i j
def initialPrefix {r n : ℕ} (a : Prefix r n) (m : Fin n) : Prefix r m.val :=
  fun t ↦ a ⟨t.val,Nat.lt_trans t.isLt m.isLt⟩
noncomputable def probability (r n : ℕ) (event : Prefix r n → Prop) : ℚ := by
  classical
  exact ((Finset.univ.filter event).card:ℚ)/2^(r*n)
noncomputable def mean (r n : ℕ) (work : Prefix r n → ℕ) : ℚ :=
  (∑ a : Prefix r n, (work a:ℚ))/2^(r*n)
noncomputable def activeProbability (r n : ℕ) : ℚ := probability r n Active
noncomputable def blockPairWork {r n : ℕ} (a : Prefix r n) : ℕ := by
  classical
  exact if Active a then ∑ i : Fin r, ∑ j : Fin r, if SamePrefix a i j then 1 else 0 else 0
noncomputable def loopIterations {r n : ℕ} (a : Prefix r n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun m : Fin n ↦ Active (initialPrefix a m))).card
noncomputable def pairIterations {r n : ℕ} (a : Prefix r n) (i j : Fin r) : ℕ := by
  classical
  exact (Finset.univ.filter (fun m : Fin n ↦
    if i=j then Active (initialPrefix a m) else SamePrefix (initialPrefix a m) i j)).card
noncomputable def totalWork {r n : ℕ} (a : Prefix r n) : ℕ :=
  ∑ m : Fin n, blockPairWork (initialPrefix a m)
noncomputable def expectedLoops (r : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (activeProbability r n:ℝ)
noncomputable def expectedWork (r : ℕ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (mean r n blockPairWork:ℝ)
noncomputable def expectedPair (r : ℕ) (i j : Fin r) : ℝ≥0∞ := by
  classical
  exact if i=j then expectedLoops r else
    ∑' n : ℕ, ENNReal.ofReal (probability r n (fun a ↦ SamePrefix a i j):ℝ)
theorem source_loop_and_pair_intervals {r n : ℕ} (a : Prefix r n) (i j : Fin r) (m : Fin n) :
    (Active (initialPrefix a m) ↔ m.val < loopIterations a) ∧
    ((if i=j then Active (initialPrefix a m) else SamePrefix (initialPrefix a m) i j) ↔
      m.val < pairIterations a i j) := by sorry
theorem work_pair_identity {r n : ℕ} (a : Prefix r n) :
    totalWork a=(∑ i : Fin r, ∑ j : Fin r, pairIterations a i j) ∧
      totalWork a=(∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, pairIterations a i j)+r*loopIterations a := by sorry
theorem fair_pair_tail (r n : ℕ) (i j : Fin r) (h : i ≠ j) :
    probability r n (fun a ↦ SamePrefix a i j)=1/(2:ℚ)^n := by sorry
theorem active_union_bound (r n : ℕ) :
    activeProbability r n ≤ (r:ℚ)^2/(2:ℚ)^(n+1) := by sorry
theorem expected_loops_bound (r : ℕ) (hr : 2 ≤ r) :
    expectedLoops r ≤ ENNReal.ofReal (2*Real.log r/Real.log 2+2) := by sorry
theorem expected_pair_value (r : ℕ) (i j : Fin r) (h : i ≠ j) : expectedPair r i j=2 := by sorry
theorem expected_work_identity (r : ℕ) :
    expectedWork r=2*r*(r-1)+(r:ℝ≥0∞)*expectedLoops r := by sorry
theorem expected_work_quadratic (r : ℕ) (hr : 2 ≤ r) : expectedWork r ≤ 8*(r:ℝ≥0∞)^2 := by sorry
theorem actual_prefix_expectations (r : ℕ) :
    expectedLoops r=(⨆ n : ℕ, ENNReal.ofReal (mean r n loopIterations:ℝ)) ∧
      expectedWork r=(⨆ n : ℕ, ENNReal.ofReal (mean r n totalWork:ℝ)) := by sorry
end ANTLocal.Ch20.EDFPartitions
