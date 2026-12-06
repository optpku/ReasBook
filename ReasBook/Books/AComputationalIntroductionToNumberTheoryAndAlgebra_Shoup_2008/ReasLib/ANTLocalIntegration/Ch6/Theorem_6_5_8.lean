/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Theorem 6 5 8: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem coprime_cyclic_product (G₁ G₂ : Type*) [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₁] [Finite G₂] [IsAddCyclic G₁] [IsAddCyclic G₂]
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) : IsAddCyclic (G₁ × G₂) := by
      exact AddGroup.isAddCyclic_prod_iff.mpr ⟨inferInstance, inferInstance, hcop⟩

theorem coprime_product_generator {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [Finite G₁] [Finite G₂] (a₁ : G₁) (a₂ : G₂)
    (h₁ : AddSubgroup.zmultiples a₁ = ⊤) (h₂ : AddSubgroup.zmultiples a₂ = ⊤)
    (hcop : Nat.Coprime (Nat.card G₁) (Nat.card G₂)) :
    AddSubgroup.zmultiples (a₁, a₂) = ⊤ := by
      apply AddSubgroup.eq_top_of_card_eq
      rw [Nat.card_zmultiples, Prod.addOrderOf, addOrderOf_eq_card_of_zmultiples_eq_top h₁,
        addOrderOf_eq_card_of_zmultiples_eq_top h₂, hcop.lcm_eq_mul, Nat.card_prod]

end ANT.Ch6

end
