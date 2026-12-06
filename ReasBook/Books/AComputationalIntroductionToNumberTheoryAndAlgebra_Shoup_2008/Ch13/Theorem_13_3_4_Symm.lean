/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Inverse of a bundled linear equivalence

Reusable core API for Shoup, Theorem 13.3.4 (section 13.3): the inverse of an `R`-module
isomorphism `e : M ≃ₗ[R] M'` is the bundled `R`-module isomorphism
`inverse e = e.symm : M' ≃ₗ[R] M`, together with its value rule, both inverse laws, and
bijectivity.

The canonical owner is mathlib's `LinearEquiv`; no new structure or class is introduced here.
-/

open scoped LinearEquiv

public section

universe u v w

namespace Ch13

variable {R : Type u} {M : Type v} {M' : Type w}
  [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']

/-- The inverse `R`-module isomorphism `inverse e : M' ≃ₗ[R] M` of `e : M ≃ₗ[R] M'`, namely
`LinearEquiv.symm e`. -/
noncomputable def inverse (e : M ≃ₗ[R] M') : M' ≃ₗ[R] M :=
  e.symm

/-- The inverse isomorphism `inverse e` is the canonical `LinearEquiv.symm e`. -/
theorem inverse_eq_symm (e : M ≃ₗ[R] M') : inverse e = e.symm := sorry

/-- The inverse isomorphism `inverse e` acts as `x ↦ e.symm x`. -/
theorem inverse_apply (e : M ≃ₗ[R] M') (x : M') : inverse e x = e.symm x := sorry

/-- `e` composed with its inverse is the identity on `M'`. -/
theorem apply_inverse_apply (e : M ≃ₗ[R] M') (x : M') : e (inverse e x) = x := sorry

/-- The inverse composed with `e` is the identity on `M`. -/
theorem inverse_apply_apply (e : M ≃ₗ[R] M') (y : M) : inverse e (e y) = y := sorry

/-- The inverse function `e⁻¹ : M' → M` is a bijection. -/
theorem inverse_bijective (e : M ≃ₗ[R] M') : Function.Bijective (inverse e : M' → M) := sorry

/-- The inverse function `e⁻¹ : M' → M` is `R`-linear. -/
theorem inverse_isLinearMap (e : M ≃ₗ[R] M') : IsLinearMap R (inverse e : M' → M) := sorry

end Ch13

end
