/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 9: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem units_fifteen_exponent :
    Nat.card (ZMod 15)ˣ = 8 ∧ (∀ a : (ZMod 15)ˣ, orderOf a ∣ 4) ∧
      ¬ IsCyclic (ZMod 15)ˣ := by sorry

end ANT.Ch6

end
