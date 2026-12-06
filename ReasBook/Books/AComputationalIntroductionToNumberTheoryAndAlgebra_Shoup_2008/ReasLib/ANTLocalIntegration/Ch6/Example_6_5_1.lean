/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 1: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem integers_generator_one : AddSubgroup.zmultiples (1 : ℤ) = ⊤ := by sorry

theorem integers_generated_subgroup (m : ℤ) :
    (AddSubgroup.zmultiples m : Set ℤ) = Set.range (fun z : ℤ ↦ m * z) := by sorry

theorem integers_only_generators (m : ℤ) :
    AddSubgroup.zmultiples m = ⊤ ↔ m = 1 ∨ m = -1 := by sorry

end ANT.Ch6

end
