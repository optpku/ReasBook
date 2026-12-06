/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Complement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_4_13_ProductFactors

/-!
# Exercise 6.4.13: image factors of a product isomorphism are an internal direct product

Shoup, Exercise 6.34 (labelled Exercise 6.4.13 here): let `G`, `G₁`, `G₂` be abelian groups and let
`ρ : G₁ × G₂ ≃+ G` be an additive group isomorphism. With

  `H₁ := ρ(G₁ × {0})`   and   `H₂ := ρ({0} × G₂)`,

the group `G` is the internal direct product of `H₁` and `H₂`.

The source's Theorem 6.25 fixes the phrase *internal direct product* to mean `H₁ + H₂ = G` together
with `H₁ ∩ H₂ = {0_G}`. In mathlib the canonical owner of that notion is `AddSubgroup.IsComplement'`
(`(+) : H₁ × H₂ → G` is a bijection); the two source clauses are recovered by the companion
theorems `exercise_6_4_13_sup_eq_top` and `exercise_6_4_13_disjoint`, which are the additive
transports of `Subgroup.IsComplement'.sup_eq_top` and `Subgroup.IsComplement'.disjoint`.

The two factors are carried by `Ch6.imageFirstFactor` and `Ch6.imageSecondFactor` from
`Ch6.Exercise_6_4_13_ProductFactors`, the bundled subgroup images of the canonical product
subgroups `⊤.prod ⊥` and `⊥.prod ⊤` of `G₁ × G₂` under the additive homomorphism underlying `ρ`.
Their set-builder reading `H₁ = ρ(G₁ × {0})` is recovered by the membership specs there.
-/

public section

universe u v w

namespace Ch6

variable {G₁ : Type u} {G₂ : Type v} {G : Type w}
variable [AddCommGroup G₁] [AddCommGroup G₂] [AddCommGroup G]

/-- Exercise 6.4.13: if `G`, `G₁`, `G₂` are abelian groups and `ρ : G₁ × G₂ ≃+ G` is an additive
group isomorphism, then `G` is the internal direct product of `H₁ = ρ(G₁ × {0_{G₂}})` and
`H₂ = ρ({0_{G₁}} × G₂)`. Formally, the two image subgroups `imageFirstFactor ρ` and
`imageSecondFactor ρ` are complementary in the canonical sense `AddSubgroup.IsComplement'`, i.e.
`(+) : imageFirstFactor ρ × imageSecondFactor ρ → G` is a bijection. -/
theorem exercise_6_4_13 (ρ : G₁ × G₂ ≃+ G) :
    AddSubgroup.IsComplement' (imageFirstFactor ρ) (imageSecondFactor ρ) :=
  sorry

/-- IsCompl bridge for Exercise 6.4.13: the two image factors of `ρ` form an `IsCompl` pair of
subgroups of `G`. This is the canonical-lattice face of the internal-direct-product conclusion. -/
theorem exercise_6_4_13_isCompl (ρ : G₁ × G₂ ≃+ G) :
    IsCompl (imageFirstFactor ρ) (imageSecondFactor ρ) :=
  sorry

/-- Sum-clause bridge for Exercise 6.4.13: `H₁ + H₂ = G`, i.e.
`imageFirstFactor ρ ⊔ imageSecondFactor ρ = ⊤`. -/
theorem exercise_6_4_13_sup_eq_top (ρ : G₁ × G₂ ≃+ G) :
    imageFirstFactor ρ ⊔ imageSecondFactor ρ = ⊤ :=
  sorry

/-- Trivial-intersection bridge for Exercise 6.4.13: `H₁ ∩ H₂ = {0_G}`, expressed as
`Disjoint (imageFirstFactor ρ) (imageSecondFactor ρ)`. -/
theorem exercise_6_4_13_disjoint (ρ : G₁ × G₂ ≃+ G) :
    Disjoint (imageFirstFactor ρ) (imageSecondFactor ρ) :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.4.13: the internal-direct-product owner
-- `AddSubgroup.IsComplement'` (bijectivity of `(+) : H × K → G`), the non-additive lattice bridges
-- `Subgroup.IsComplement'.sup_eq_top`/`.disjoint`/`.isCompl`, and the subgroup-image builder
-- `AddSubgroup.map` with the product subgroup and its equivalence.
#check @AddSubgroup.IsComplement'
#check @AddSubgroup.isComplement_iff_existsUnique
#check @AddSubgroup.IsComplement.existsUnique
#check @Subgroup.IsComplement'.isCompl
#check @Subgroup.IsComplement'.sup_eq_top
#check @Subgroup.IsComplement'.disjoint
#check @AddSubgroup.map
#check @AddSubgroup.prod
#check @AddSubgroup.prodEquiv
#check @AddSubgroup.disjoint_def
