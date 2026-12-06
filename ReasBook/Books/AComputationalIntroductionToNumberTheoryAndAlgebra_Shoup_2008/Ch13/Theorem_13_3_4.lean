/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Definition_13_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_3_4_Symm
public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# Theorem 13.3.4: the inverse of a module isomorphism

Shoup, Theorem 13.3.4 (section 13.3): if `ρ` is an `R`-module isomorphism of `M` with `M'`, then
the inverse function `ρ⁻¹` is an `R`-module isomorphism of `M'` with `M`.

The canonical owner is mathlib's bundled linear equivalence `M ≃ₗ[R] M'`, whose inverse
equivalence is `LinearEquiv.symm`. The reusable `symm` API lives in `Ch13/Theorem_13_3_4_Symm.lean`;
this file keeps the source-facing labeled entry and thin bridges to that core.
-/

open scoped LinearEquiv

public section

universe u v w

namespace Ch13

variable {R : Type u} {M : Type v} {M' : Type w}
  [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']

/-- Abstract: Theorem 13.3.4. If `ρ : M → M'` is an `R`-module isomorphism of `M` with `M'`
(i.e. `e : M ≃ₗ[R] M'`), then the inverse function `ρ⁻¹ : M' → M` is an `R`-module isomorphism of
`M'` with `M`, namely `e.symm`. -/
noncomputable def theorem_13_3_4_inverse_isModuleIso (e : M ≃ₗ[R] M') : M' ≃ₗ[R] M :=
  e.symm

/-- The source-facing inverse isomorphism agrees with the reusable core `inverse e`. -/
theorem theorem_13_3_4_inverse_eq_inverse (e : M ≃ₗ[R] M') :
    theorem_13_3_4_inverse_isModuleIso e = Ch13.inverse e := sorry

/-- The inverse function `ρ⁻¹` sends `x : M'` to `e.symm x`. -/
theorem theorem_13_3_4_inverse_apply (e : M ≃ₗ[R] M') (x : M') :
    theorem_13_3_4_inverse_isModuleIso e x = e.symm x := sorry

/-- The inverse function `ρ⁻¹ : M' → M` is a bijection, as asserted by calling it an `R`-module
isomorphism of `M'` with `M`. -/
theorem theorem_13_3_4_inverse_bijective (e : M ≃ₗ[R] M') :
    Function.Bijective (theorem_13_3_4_inverse_isModuleIso e : M' → M) := sorry

/-- The inverse function `ρ⁻¹ : M' → M` is `R`-linear, i.e. an `R`-module homomorphism in the
sense of Definition 13.3.1. -/
theorem theorem_13_3_4_inverse_isLinearMap (e : M ≃ₗ[R] M') :
    IsLinearMap R (theorem_13_3_4_inverse_isModuleIso e : M' → M) := sorry

end Ch13

end
