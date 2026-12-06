/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Shoup, printed Theorem 6.38: the sum of elements of coprime orders

The additive orders of the two elements are positive and coprime. Their sum has order equal
to the product of their orders. -/

@[expose] public section

namespace ANT.Ch6

theorem order_of_sum_coprime {G : Type*} [AddCommGroup G] (a₁ a₂ : G)
    (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : addOrderOf a₁ = n₁) (h₂ : addOrderOf a₂ = n₂) (hcop : Nat.Coprime n₁ n₂) :
    addOrderOf (a₁ + a₂) = n₁ * n₂ := by
  have hOrders : Nat.Coprime (addOrderOf a₁) (addOrderOf a₂) := by
    simpa only [h₁, h₂] using hcop
  simpa only [h₁, h₂] using
    (AddCommute.all a₁ a₂).addOrderOf_add_eq_mul_addOrderOf_of_coprime hOrders

end ANT.Ch6

end
