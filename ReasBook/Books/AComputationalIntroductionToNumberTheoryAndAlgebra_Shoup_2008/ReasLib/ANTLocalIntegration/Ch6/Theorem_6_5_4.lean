/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 4: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem finite_group_order_annihilates (G : Type*) [AddCommGroup G] [Finite G] (a : G) :
    Nat.card G • a = 0 ∧ addOrderOf a ∣ Nat.card G := by exact ⟨card_nsmul_eq_zero', addOrderOf_dvd_natCard a⟩

end ANT.Ch6

end
