/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Equiv.Defs

/-!
# The isomorphism relation on modules

For a ring `R` and `R`-modules `M`, `N`, write `M ≅ N` for the proposition that an `R`-linear
equivalence `M ≃ₗ[R] N` exists, i.e. `Nonempty (M ≃ₗ[R] N)`. This relation is reflexive,
symmetric, and transitive.
-/

public section

universe u v w z

namespace Module

variable {R : Type u} {M : Type v} {N : Type w} {P : Type z}

section Ring

variable [Ring R]

/-- Isomorphism of modules is reflexive: every `R`-module `M` admits an `R`-linear equivalence
`M ≃ₗ[R] M`, namely the identity. -/
theorem nonempty_linearEquiv_refl [AddCommGroup M] [Module R M] :
    Nonempty (M ≃ₗ[R] M) := sorry

/-- Isomorphism of modules is symmetric: an `R`-linear equivalence `M ≃ₗ[R] N` yields an
`R`-linear equivalence `N ≃ₗ[R] M`, namely its inverse. -/
theorem nonempty_linearEquiv_symm [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (e : M ≃ₗ[R] N) :
    Nonempty (N ≃ₗ[R] M) := sorry

/-- Isomorphism of modules is transitive: `R`-linear equivalences `M ≃ₗ[R] N` and `N ≃ₗ[R] P`
compose to an `R`-linear equivalence `M ≃ₗ[R] P`. -/
theorem nonempty_linearEquiv_trans [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    (e₁ : M ≃ₗ[R] N) (e₂ : N ≃ₗ[R] P) :
    Nonempty (M ≃ₗ[R] P) := sorry

end Ring

end Module

end
