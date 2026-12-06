/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Exercise_13_3_6_QuotientProduct

/-!
# Exercise 13.3.6: quotient of a product of modules by a product of submodules

Shoup, Exercise 13.9 (section 13.3): if `M = M₁ × M₂` for `R`-modules `M₁`, `M₂` and `N₁ ≤ M₁`,
`N₂ ≤ M₂` are submodules of `M₁`, `M₂`, then there is an `R`-module isomorphism
`M/(N₁ × N₂) ≅ M₁/N₁ × M₂/N₂`.

The printed word “subgroup” in this exercise requires closure under R-scalars to define the quotient module.

In Lean the product module is `M₁ × M₂`, the product subgroup `N₁ × N₂` is the product submodule
`N₁.prod N₂`, and the `R`-module isomorphism is the bundled `LinearEquiv`
`Submodule.quotientProdEquiv N₁ N₂ : ((M₁ × M₂) ⧸ (N₁.prod N₂)) ≃ₗ[R] (M₁ ⧸ N₁) × (M₂ ⧸ N₂)`.
This is constructed over a general `Ring R`, without a commutativity hypothesis, and is the binary
form of the canonical family equivalence `Submodule.quotientPi`. Its coset rule
`quotientProdEquiv_mk` is the source's componentwise quotient map
`Submodule.Quotient.mk (x₁, x₂) ↦ (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂)`.

The reusable declarations live in `Ch13.Exercise_13_3_6_QuotientProduct`.
-/

public section

universe u v w

namespace Submodule

variable (R : Type u) {M₁ : Type v} {M₂ : Type w} [Ring R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- Exercise 13.3.6: for `R`-modules `M₁`, `M₂` and submodules `N₁ ≤ M₁`, `N₂ ≤ M₂`, the
quotient `(M₁ × M₂) ⧸ (N₁.prod N₂)` is `R`-linearly isomorphic to
`M₁ ⧸ N₁ × M₂ ⧸ N₂`. -/
noncomputable def submodule_quotient_prod_equiv (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    ((M₁ × M₂) ⧸ (N₁.prod N₂)) ≃ₗ[R] (M₁ ⧸ N₁) × (M₂ ⧸ N₂) :=
  quotientProdEquiv R N₁ N₂

/-- Exercise 13.3.6 (componentwise quotient rule): the source-facing isomorphism sends the class of
`(x₁, x₂)` to the pair of classes of `x₁` and `x₂`. -/
theorem submodule_quotient_prod_equiv_mk (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) (x₁ : M₁)
    (x₂ : M₂) :
    submodule_quotient_prod_equiv R N₁ N₂ (Submodule.Quotient.mk (x₁, x₂)) =
      (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) :=
  sorry

end Submodule

end
