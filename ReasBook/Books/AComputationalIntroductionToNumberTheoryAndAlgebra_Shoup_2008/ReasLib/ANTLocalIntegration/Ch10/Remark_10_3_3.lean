/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_3_TheoremTenFourScale

@[expose] public section

open Filter

namespace Ch10

/-- The single-round error is the probability of a composite output from the whole RP loop. -/
theorem gammaRP_one_eventually_le_exp_neg_scale :
    ∃ c : ℕ → ℝ, Tendsto c atTop (nhds 1) ∧
      ∀ᶠ m : ℕ in atTop,
        ANTLocal.Primality.gamma m 1 ≤ Real.exp (-(c m) * theoremTenFourScale m) := by
  sorry

end Ch10
