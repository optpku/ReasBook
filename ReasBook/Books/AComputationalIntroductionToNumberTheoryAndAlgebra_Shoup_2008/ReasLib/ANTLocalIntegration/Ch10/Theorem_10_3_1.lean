/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality Filter
/-- Theorem 10.4; epsilon(m) tends to zero and is not a fixed arbitrary error. -/
theorem average_strong_pseudoprime_bound :
    ∃ epsilon : ℕ → ℝ, Tendsto epsilon atTop (nhds 0) ∧
      ∀ᶠ m : ℕ in atTop,
        gamma m 1 ≤ Real.exp (-(1+epsilon m) * Real.log m *
          Real.log (Real.log (Real.log m)) / Real.log (Real.log m)) := by sorry
end ANT.Ch10
