/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Notation_20_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Notation_20_5_2_SeparationTail
public import Mathlib.Analysis.Asymptotics.Lemmas

/-! PDF page 553, the end of the proof of the EDF expectation bound. -/
@[expose] public section
open Filter Asymptotics
open scoped ENNReal

namespace EdFComplexity

/-- The original real-valued arithmetic bridge, independent of the probability model. -/
theorem stepCountExpectation (ES ESne EL : ℕ → ℝ)
    (hES : ∀ r : ℕ, ES r = ESne r + (r : ℝ) * EL r)
    (hne : ∀ r : ℕ, ESne r = offDiagExpectation r)
    (holoop : EL =O[atTop] fun r : ℕ ↦ (Nat.size r : ℝ)) :
    ES =O[atTop] fun r : ℕ ↦ (r : ℝ) ^ 2 := by sorry

end EdFComplexity

namespace ANTLocal.Ch20.EDFPartitions.Notation_20_5_3

theorem realized_work_decomposition {r n : ℕ} (a : Prefix r n) :
    totalWork a = (∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, pairIterations a i j) +
      r * loopIterations a := (work_pair_identity a).2

theorem off_diagonal_expectation (r : ℕ) (i j : Fin r) (h : i ≠ j) :
    expectedPair r i j = 2 := expected_pair_value r i j h

theorem work_expectation_bound (r : ℕ) (hr : 2 ≤ r) :
    expectedWork r = 2*r*(r-1) + (r : ℝ≥0∞)*expectedLoops r ∧
      expectedWork r ≤ 2*r*(r-1) + (r : ℝ≥0∞)*(2*Nat.size r+2) ∧
      expectedWork r ≤ 8*(r : ℝ≥0∞)^2 := by sorry

end ANTLocal.Ch20.EDFPartitions.Notation_20_5_3
