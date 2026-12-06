/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 7: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem generator_hom_surjective {G : Type*} [AddCommGroup G]
    (a : G) (ha : AddSubgroup.zmultiples a = ⊤) :
    Function.Surjective (zmultiplesHom G a) := by sorry

end ANT.Ch6

end
