/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2
@[expose] public section
open scoped ENNReal
namespace ANTLocal.Ch20.EDFPartitions.Notation_20_5_2
theorem work_decomposition {r n : ℕ} (a : Prefix r n) :
    totalWork a=(∑ i : Fin r, ∑ j ∈ Finset.univ.erase i, pairIterations a i j)+r*loopIterations a :=
  (work_pair_identity a).2
theorem off_diagonal_pair_mean (r : ℕ) (i j : Fin r) (h : i ≠ j) :
    expectedPair r i j=2 := expected_pair_value r i j h
theorem work_expectation_decomposition (r : ℕ) :
    expectedWork r=2*r*(r-1)+(r:ℝ≥0∞)*expectedLoops r := expected_work_identity r
theorem total_work_bound (r : ℕ) (hr : 2 ≤ r) :
    expectedWork r ≤ 8*(r:ℝ≥0∞)^2 := expected_work_quadratic r hr
end ANTLocal.Ch20.EDFPartitions.Notation_20_5_2
