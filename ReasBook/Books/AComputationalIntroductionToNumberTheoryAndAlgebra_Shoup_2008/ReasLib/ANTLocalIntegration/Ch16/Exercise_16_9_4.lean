/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Minpoly.Field

/-!
# Exercise 16.9.4: minimal polynomials along an `F`-algebra homomorphism

Source: Shoup, "A computational introduction to number theory and algebra", §16.5
(*Minimal polynomials*); the passage is printed as `EXERCISE 16.8` in the source.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 458.



Here `φ` and `φ'` are mathlib's `minpoly F α` and `minpoly F (ρ α)`. The two conclusions are
stated atomically: `exercise_16_9_4_dvd` and `exercise_16_9_4_eq_of_injective`.
-/

@[expose] public section

open Polynomial

namespace Ch16

variable {F : Type u} {E : Type v} {E' : Type w}
  [Field F] [Ring E] [Algebra F E] [Ring E'] [Algebra F E']

/-- **Exercise 16.9.4 (1)**: for an `F`-algebra homomorphism `ρ : E ⟶ E'` and `α ∈ E`, the
minimal polynomial `φ'` of `ρ α` over `F` divides the minimal polynomial `φ` of `α` over `F`. -/
theorem exercise_16_9_4_dvd (ρ : E →ₐ[F] E') (α : E) :
    minpoly F (ρ α) ∣ minpoly F α :=
  sorry

/-- **Exercise 16.9.4 (2)**: if the `F`-algebra homomorphism `ρ : E ⟶ E'` is injective, the
minimal polynomial `φ'` of `ρ α` over `F` equals the minimal polynomial `φ` of `α` over `F`. -/
theorem exercise_16_9_4_eq_of_injective (ρ : E →ₐ[F] E') (α : E)
    (hρ : Function.Injective ρ) :
    minpoly F (ρ α) = minpoly F α :=
  sorry

end Ch16

end
