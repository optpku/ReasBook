/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Galois.NormalBasis

/-!
# Exercise 19.4.9: the normal basis theorem over a finite field

Let `E` be an extension of degree `ℓ = Module.finrank K E` over a finite field `K`, and let
`σ = FiniteField.frobeniusAlgHom K E` be the Frobenius map of `E` over `K`, acting by
`x ↦ x ^ (#K)`.

* (a) The minimal polynomial of the `K`-linear map `σ` is `X ^ ℓ - 1`.
* (b) There exists `β ∈ E` whose minimal polynomial under the §18.6 polynomial action
  `g ⊙ x = g(σ) x` on `E` is `X ^ ℓ - 1`, i.e. `β` is annihilated by `X ^ ℓ - 1` and every
  polynomial annihilating `β` is divisible by `X ^ ℓ - 1`.
* (c) For such a `β`, the Frobenius orbit `β, σ β, …, σ ^ (ℓ - 1) β` is a `K`-basis of `E`;
  such a basis is called a *normal basis*.

The statements are Frobenius-indexed corollaries of mathlib's general normal basis theorem
`exists_linearIndependent_algEquiv_apply_of_finite`, the finiteness of the Frobenius orbit
`FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow`, and of
`FiniteField.minpoly_frobeniusAlgHom`. The polynomial action is written through
`Polynomial.aeval` applied to `σ.toLinearMap`.
-/

public section

universe u

open Polynomial Module

namespace Ch19.Exercise_19_4_9

variable {K E : Type u} [Field K] [Fintype K] [Field E] [Finite E] [Algebra K E]

/-- The Frobenius orbit `β, σ β, …, σ ^ (ℓ - 1) β` of `β ∈ E`, with
`ℓ = Module.finrank K E`, indexed by `Fin ℓ`. -/
noncomputable def frobeniusOrbit (β : E) : Fin (Module.finrank K E) → E :=
  fun i ↦ ((FiniteField.frobeniusAlgHom K E) ^ (i : ℕ)) β

omit [Finite E] in
/-- The `i`-th element of the Frobenius orbit of `β` is `σ ^ i β`. -/
theorem frobeniusOrbit_apply (β : E) (i : Fin (Module.finrank K E)) :
    frobeniusOrbit (β : E) i = ((FiniteField.frobeniusAlgHom K E) ^ (i : ℕ)) β := by
  simp only [frobeniusOrbit]

/-- Exercise 19.4.9 (a): the minimal polynomial of the Frobenius map `σ` of a finite field
extension `E` over the finite field `K`, viewed as a `K`-linear map `σ.toLinearMap`, is
`(X : K[X]) ^ Module.finrank K E - 1`. -/
theorem minpoly_frobenius :
    minpoly K (FiniteField.frobeniusAlgHom K E).toLinearMap =
      (X : K[X]) ^ Module.finrank K E - 1 := sorry

/-- Exercise 19.4.9 (b): there exists `β ∈ E` whose minimal polynomial under the Frobenius
map `σ` is `(X : K[X]) ^ Module.finrank K E - 1`: `β` is annihilated by `X ^ ℓ - 1` under
the action `g ⊙ x = g(σ) x`, and every polynomial `g` annihilating `β` is divisible by
`X ^ ℓ - 1`. -/
theorem exists_minpoly_frobenius :
    ∃ β : E,
      aeval (FiniteField.frobeniusAlgHom K E).toLinearMap
          ((X : K[X]) ^ Module.finrank K E - 1) β = 0 ∧
        ∀ g : K[X], aeval (FiniteField.frobeniusAlgHom K E).toLinearMap g β = 0 →
          ((X : K[X]) ^ Module.finrank K E - 1) ∣ g := sorry

/-- Exercise 19.4.9 (c): there exist `β ∈ E` and a `K`-basis `b` of `E` indexed by
`Fin (Module.finrank K E)` whose `i`-th vector is `σ ^ i β`, i.e. the Frobenius orbit
`β, σ β, …, σ ^ (ℓ - 1) β` is a basis of `E` over `K`, a *normal basis*. -/
theorem exists_frobeniusNormalBasis :
    ∃ β : E, ∃ b : Module.Basis (Fin (Module.finrank K E)) K E,
      ∀ i : Fin (Module.finrank K E),
        b i = ((FiniteField.frobeniusAlgHom K E) ^ (i : ℕ)) β := sorry

end Ch19.Exercise_19_4_9

/-
Canonical vocabulary behind Exercise 19.4.9: mathlib's Frobenius, its minimal polynomial,
its finiteness as an automorphism, and the general normal basis theorem.
-/
#check @FiniteField.frobeniusAlgHom
#check @FiniteField.minpoly_frobeniusAlgHom
#check @FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow
#check @IsGalois.normalBasis
#check @exists_linearIndependent_algEquiv_apply

end
