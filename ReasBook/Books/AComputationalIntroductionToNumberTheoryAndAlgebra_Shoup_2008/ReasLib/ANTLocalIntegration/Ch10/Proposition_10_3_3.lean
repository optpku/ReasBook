/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_3_GammaTwoStage

/-! Equation (10.7), comparing one and k independent rounds at the same upper bound m. -/

@[expose] public section

namespace Ch10

theorem gammaMR_roundErrorBound (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    gammaMR m k ≤ (gammaMR m 1 / (1 - gammaMR m 1)) * (4 : ℝ) ^ (-(k : ℤ) + 1) := by
  sorry

end Ch10
