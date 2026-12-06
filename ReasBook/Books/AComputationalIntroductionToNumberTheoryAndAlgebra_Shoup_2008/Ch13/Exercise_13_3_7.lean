/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Isomorphisms

open scoped LinearMap

/-!
# Exercise 13.3.7: `(N₁ + N₂)/N₂ ≅ N₁/(N₁ ∩ N₂)`

Shoup, Exercise 13.10 (section 13.3): let `M` be an `R`-module with submodules `N₁` and `N₂`.
Then there is an `R`-module isomorphism

  `(N₁ + N₂)/N₂ ≅ N₁/(N₁ ∩ N₂)`.

In Lean the sum `N₁ + N₂` is `N₁ ⊔ N₂`, and for a submodule `N ≤ M` the quotient of `N` by
a submodule `N' ≤ N` is the quotient `N ⧸ Submodule.comap N.subtype N'` of the subtype `N`.
Thus the source's `(N₁ + N₂)/N₂` is
`(N₁ ⊔ N₂) ⧸ Submodule.comap (N₁ ⊔ N₂).subtype N₂` and the source's `N₁/(N₁ ∩ N₂)` is
`N₁ ⧸ (Submodule.comap N₁.subtype N₁ ⊓ Submodule.comap N₁.subtype N₂)`, where
`Submodule.comap N₁.subtype N₁ = ⊤` and `Submodule.comap N₁.subtype N₂` is `N₁ ∩ N₂`
transported into `N₁`.

This is the canonical second isomorphism theorem for submodules, owned by
`LinearMap.quotientInfEquivSupQuotient`.
-/

public section

universe u v

/- Exercise 13.3.7: for a ring `R`, an `R`-module `M`, and submodules `N₁ N₂ ≤ M`, there is an
`R`-linear equivalence
`N₁/(N₁ ∩ N₂) ≃ₗ[R] (N₁ + N₂)/N₂`, where the intersection `N₁ ∩ N₂` is represented inside
the subtype `N₁`. -/
#check (LinearMap.quotientInfEquivSupQuotient :
  {R : Type u} → {M : Type v} → [Ring R] → [AddCommGroup M] → [Module R M] →
    (N₁ N₂ : Submodule R M) →
      ((N₁ ⧸ (Submodule.comap N₁.subtype N₁ ⊓ Submodule.comap N₁.subtype N₂)) ≃ₗ[R]
        ((↥(N₁ ⊔ N₂)) ⧸ Submodule.comap (N₁ ⊔ N₂).subtype N₂)))

end
