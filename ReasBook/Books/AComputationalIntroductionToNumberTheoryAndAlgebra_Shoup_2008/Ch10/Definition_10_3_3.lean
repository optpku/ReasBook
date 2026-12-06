/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime
/-- C1=the inner RP output is composite; H1=the remaining rounds accept.
All probabilities below are explicit finite sums under the inner RP(m,1) law. -/
theorem two_stage_conditional_error (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    gamma m k = secondStageBadHalt m k / secondStageHalt m k ∧
    secondStageBadHalt m k ≤ (4:ℝ)^(-(k:ℤ)+1) * gamma m 1 ∧
    1-gamma m 1 ≤ secondStageHalt m k ∧
    gamma m k ≤ (4:ℝ)^(-(k:ℤ)+1) * gamma m 1 / (1-gamma m 1) := by sorry
end ANT.Ch10
