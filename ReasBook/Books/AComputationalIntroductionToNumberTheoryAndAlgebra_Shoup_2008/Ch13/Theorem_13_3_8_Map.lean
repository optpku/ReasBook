/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# The `R`-module of functions `M → M'` and pointwise rules for `Hom_R(M, M')`

Shoup, Theorem 13.12 (labelled here as Theorem 13.3.8): if `M` and `M'` are `R`-modules, then the
set `Map(M, M')` of all functions `M → M'` is an `R`-module under pointwise addition and scalar
multiplication (Shoup, Example 13.10), and

  `Hom_R(M, M') = {σ ∈ Map(M, M') : σ is R-linear}`

is a submodule of `Map(M, M')`.

The `R`-module structure on `Map(M, M')` is mathlib's canonical `Module R (M → M')` instance,
with `(c • σ) x = c • σ x` and `(σ + τ) x = σ x + τ x`. The value rules below also record that
the bundled addition and scalar action on `Hom_R(M, M') = (M →ₗ[R] M')` are pointwise on the
underlying functions.

This module is a reusable foundation for later Chapter 13 items about `Hom_R(M, M')`.
-/

public section

universe u v w

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']

/-- Shoup Example 13.10 in the form used for Theorem 13.3.8: the pointwise scalar multiplication on
the `R`-module `Map(M, M') = (M → M')` is `(c • σ) x = c • σ x`. -/
theorem map_smul_apply {R : Type u} {M : Type v} {M' : Type w} [Semiring R]
    [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M'] (c : R) (σ : M → M') (x : M) :
    (c • σ) x = c • σ x :=
  rfl

/-- The pointwise addition on the `R`-module `Map(M, M') = (M → M')` is `(σ + τ) x = σ x + τ x`. -/
theorem map_add_apply {M : Type v} {M' : Type w} [AddCommMonoid M] [AddCommMonoid M']
    (σ τ : M → M') (x : M) :
    (σ + τ) x = σ x + τ x :=
  rfl

/-- Adding two `R`-linear maps is pointwise addition of their underlying functions. -/
theorem map_coe_add (σ τ : M →ₗ[R] M') :
    ((σ + τ : M →ₗ[R] M') : M → M') = (σ : M → M') + (τ : M → M') :=
  sorry

/-- Scaling an `R`-linear map is pointwise scalar multiplication of its underlying function. -/
theorem map_coe_smul (c : R) (σ : M →ₗ[R] M') :
    ((c • σ : M →ₗ[R] M') : M → M') = c • (σ : M → M') :=
  sorry

end LinearMap

end
