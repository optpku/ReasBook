/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 15: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem exponent_attained (G : Type*) [AddCommGroup G] (hm : AddMonoid.exponent G ≠ 0) :
    ∃ a : G, addOrderOf a = AddMonoid.exponent G := by
      exact AddMonoid.exists_addOrderOf_eq_exponent (AddMonoid.exponent_ne_zero.mp hm)

theorem cyclic_iff_order_equals_exponent (G : Type*) [AddCommGroup G] [Finite G] :
    IsAddCyclic G ↔ Nat.card G = AddMonoid.exponent G := by
      rw [eq_comm]
      exact IsAddCyclic.iff_exponent_eq_card

end ANT.Ch6

end
