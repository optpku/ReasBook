/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Quotient.Pi

/-!
# Quotients of products of modules

For `R`-modules `M₁`, `M₂` and submodules `N₁ ≤ M₁`, `N₂ ≤ M₂`, the quotient of the product
module `M₁ × M₂` by the product submodule `N₁.prod N₂` is `R`-linearly isomorphic to the product
of the quotients `M₁ ⧸ N₁` and `M₂ ⧸ N₂`. This is the binary case of the canonical family
equivalence `Submodule.quotientPi`.
-/

public section

universe u v w

namespace Submodule

variable (R : Type u) {M₁ : Type v} {M₂ : Type w} [Ring R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]

/-- The componentwise quotient map from `M₁ × M₂` to `M₁ ⧸ N₁ × M₂ ⧸ N₂`. -/
noncomputable def quotientProdMap (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    (M₁ × M₂) →ₗ[R] (M₁ ⧸ N₁) × (M₂ ⧸ N₂) :=
  LinearMap.prod ((N₁.mkQ.comp (LinearMap.fst R M₁ M₂)))
    ((N₂.mkQ.comp (LinearMap.snd R M₁ M₂)))

/-- The kernel of `quotientProdMap` is the product submodule `N₁.prod N₂`. -/
theorem ker_quotientProdMap (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    LinearMap.ker (quotientProdMap R N₁ N₂) = N₁.prod N₂ :=
  sorry

/-- The map from `M₁ ⧸ N₁ × M₂ ⧸ N₂` to `(M₁ × M₂) ⧸ (N₁.prod N₂)` sending a pair of cosets
to the coset of a pair of representatives. -/
noncomputable def prodQuotientMap (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    (M₁ ⧸ N₁) × (M₂ ⧸ N₂) →ₗ[R] (M₁ × M₂) ⧸ (N₁.prod N₂) :=
  let Q := (M₁ × M₂) ⧸ (N₁.prod N₂)
  let f₁ : M₁ ⧸ N₁ →ₗ[R] Q :=
    N₁.liftQ ((N₁.prod N₂).mkQ.comp (LinearMap.inl R M₁ M₂)) fun x hx ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_prod.mpr ⟨hx, N₂.zero_mem⟩)
  let f₂ : M₂ ⧸ N₂ →ₗ[R] Q :=
    N₂.liftQ ((N₁.prod N₂).mkQ.comp (LinearMap.inr R M₁ M₂)) fun y hy ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_prod.mpr ⟨N₁.zero_mem, hy⟩)
  LinearMap.coprod f₁ f₂

/-- The quotient `(M₁ × M₂) ⧸ (N₁.prod N₂)` is `R`-linearly isomorphic to
`M₁ ⧸ N₁ × M₂ ⧸ N₂`, via the componentwise quotient map. -/
noncomputable def quotientProdEquiv (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) :
    ((M₁ × M₂) ⧸ (N₁.prod N₂)) ≃ₗ[R] (M₁ ⧸ N₁) × (M₂ ⧸ N₂) where
  toFun := (N₁.prod N₂).liftQ (quotientProdMap R N₁ N₂) (by
    rw [ker_quotientProdMap])
  invFun := prodQuotientMap R N₁ N₂
  map_add' := sorry
  map_smul' := sorry
  left_inv := sorry
  right_inv := sorry

/-- Computation rule for `quotientProdEquiv`: the class of `(x₁, x₂)` maps to the pair of classes
of `x₁` and `x₂`. -/
theorem quotientProdEquiv_mk (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) (x₁ : M₁) (x₂ : M₂) :
    quotientProdEquiv R N₁ N₂ (Submodule.Quotient.mk (x₁, x₂)) =
      (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) :=
  sorry

/-- Computation rule for the inverse of `quotientProdEquiv`: the pair of classes of `x₁` and
`x₂` maps back to the class of the pair `(x₁, x₂)`. -/
theorem quotientProdEquiv_symm_apply_mk (N₁ : Submodule R M₁) (N₂ : Submodule R M₂) (x₁ : M₁)
    (x₂ : M₂) :
    (quotientProdEquiv R N₁ N₂).symm (Submodule.Quotient.mk x₁, Submodule.Quotient.mk x₂) =
      Submodule.Quotient.mk (x₁, x₂) :=
  sorry

end Submodule

end
