/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The map induced on a quotient by a linear map (Theorem 13.3.6)

Shoup, Theorem 13.3.6 (section 13.3): for an `R`-linear map `ρ : M →ₗ[R] M'` and a submodule
`N : Submodule R M` with `N ≤ ker ρ`, there is an `R`-linear map
`ρ̄ : M ⧸ N →ₗ[R] M'` sending the class `[α]_N` to `ρ α`. Moreover `range ρ̄ = range ρ`, and
`ρ̄` is injective if and only if `N = ker ρ`.

The concrete owner of `ρ̄` is mathlib's `Submodule.liftQ N ρ h`. The lemma
`ker_liftQ_eq_bot'` supplies only the direction `N = ker ρ → injection`; the converse, and hence
the full injectivity criterion, is the project bridge `quotient_descent_injective`.
-/

public section

universe u v w

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w} [Ring R] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R M']

/-- Theorem 13.3.6. For an `R`-linear map `ρ : M →ₗ[R] M'` and a submodule `N` of `M` with
`N ≤ ker ρ`, there is an `R`-linear map `ρ̄ : M ⧸ N →ₗ[R] M'` carrying the class `[α]_N` of `α`
to `ρ α`. -/
theorem quotient_descent_apply (ρ : M →ₗ[R] M') (N : Submodule R M) (h : N ≤ ker ρ) :
    ∃ ρbar : M ⧸ N →ₗ[R] M', ∀ α : M, ρbar (Submodule.Quotient.mk α) = ρ α := sorry

/-- The class evaluation rule for the induced map `Submodule.liftQ N ρ h`. -/
theorem quotient_descent_apply_mk (ρ : M →ₗ[R] M') (N : Submodule R M) (h : N ≤ ker ρ)
    (α : M) : Submodule.liftQ N ρ h (Submodule.Quotient.mk α) = ρ α := sorry

/-- The induced map on `M ⧸ N` has the same image as `ρ`: `Im ρ̄ = Im ρ`. -/
theorem quotient_descent_range (ρ : M →ₗ[R] M') (N : Submodule R M) (h : N ≤ ker ρ) :
    (Submodule.liftQ N ρ h).range = ρ.range := sorry

/-- The induced map on `M ⧸ N` is injective if and only if `N = ker ρ`. -/
theorem quotient_descent_injective (ρ : M →ₗ[R] M') (N : Submodule R M) (h : N ≤ ker ρ) :
    Function.Injective (Submodule.liftQ N ρ h) ↔ N = ker ρ := sorry

end LinearMap

/-! Canonical mathlib owners behind the statement. -/

#check @Submodule.liftQ
#check @Submodule.liftQ_apply
#check @Submodule.range_liftQ
#check @Submodule.ker_liftQ_eq_bot'
#check @LinearMap.ker_eq_bot
