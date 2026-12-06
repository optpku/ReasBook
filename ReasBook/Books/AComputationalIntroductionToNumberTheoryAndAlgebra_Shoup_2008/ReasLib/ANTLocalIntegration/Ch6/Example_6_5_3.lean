/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 3: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

/-- The JSON stops before the displayed linear combination. The full original
Example 6.55 also proves that this two-generated group is not cyclic. -/
theorem integer_pair_coordinates (z₁ z₂ : ℤ) :
    z₁ • ((1, 0) : ℤ × ℤ) + z₂ • ((0, 1) : ℤ × ℤ) = (z₁, z₂) := by sorry

theorem integer_pair_generated :
    AddSubgroup.closure {((1, 0) : ℤ × ℤ), ((0, 1) : ℤ × ℤ)} = ⊤ := by sorry

theorem integer_pair_not_cyclic : ¬ IsAddCyclic (ℤ × ℤ) := by sorry

end ANT.Ch6

end
