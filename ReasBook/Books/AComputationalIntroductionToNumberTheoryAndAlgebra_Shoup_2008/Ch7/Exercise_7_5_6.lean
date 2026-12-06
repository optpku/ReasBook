/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Ideal.Prod

/-!
# Exercise 7.5.6: the product of two ideals

Shoup, Exercise 7.30 (carried under this item's label `Exercise 7.5.6`). Let `I₁` be an ideal of
`R₁`, and `I₂` an ideal of `R₂`. Show that `I₁ × I₂` is an ideal of `R₁ × R₂`.

No new owner is introduced. The source's `I₁ × I₂` is mathlib's
`Ideal.prod I₁ I₂ : Ideal (R₁ × R₂)`, whose underlying set is
`(I₁ : Set R₁) ×ˢ (I₂ : Set R₂)` by `Ideal.coe_prod` and whose membership is componentwise by
`Ideal.mem_prod`. The exercise assertion is the two-sidedness of this ideal, exposed below as the
labeled theorem and as the inferrable instance `Ideal.instIsTwoSidedProd` in the non-commutative
semiring setting.
-/

public section

universe u v

namespace Ch7

/-- **Exercise 7.5.6**. Let `I₁` be an ideal of `R₁`, and `I₂` an ideal of `R₂`.
Then the Cartesian product `I₁ × I₂`, realized as `Ideal.prod I₁ I₂`,
is an ideal of the product ring `R₁ × R₂`. Its underlying set is `I₁ × I₂` by
`Ideal.coe_prod`, and two-sidedness (the ring-level closure of the product ideal) is the
content asserted here. -/
theorem exercise_7_5_6_isIdeal {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) [I₁.IsTwoSided] [I₂.IsTwoSided] :
    (Ideal.prod I₁ I₂).IsTwoSided :=
  sorry

end Ch7

namespace Ideal

/-- Reusable two-sidedness instance for a product ideal: if `I₁ : Ideal R₁` and `I₂ : Ideal R₂`
are two-sided ideals over arbitrary semirings, then the product ideal `Ideal.prod I₁ I₂` of
`R₁ × R₂` is two-sided. -/
instance instIsTwoSidedProd {R₁ : Type u} {R₂ : Type v} [Semiring R₁] [Semiring R₂]
    (I₁ : Ideal R₁) (I₂ : Ideal R₂) [I₁.IsTwoSided] [I₂.IsTwoSided] :
    (Ideal.prod I₁ I₂).IsTwoSided :=
  sorry

end Ideal

end

-- Canonical mathlib owners reused by Exercise 7.5.6.
#check @Ideal.prod
#check @Ideal.mem_prod
#check @Ideal.coe_prod
#check @Ch7.exercise_7_5_6_isIdeal
#check @Ideal.instIsTwoSidedProd
