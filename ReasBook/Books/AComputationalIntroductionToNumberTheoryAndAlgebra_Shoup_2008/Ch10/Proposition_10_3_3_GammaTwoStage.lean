/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_3_1_GammaMR

@[expose] public section

namespace Ch10

/-- The one-round output has positive probability of being prime. -/
theorem gammaMR_one_sub_pos (m : ℕ) (hm : 2 ≤ m) : 0 < 1 - gammaMR m 1 := by sorry

end Ch10
