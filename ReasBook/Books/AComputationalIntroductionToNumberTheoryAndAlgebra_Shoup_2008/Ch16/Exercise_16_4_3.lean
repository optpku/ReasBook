/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Complex.Basic

/-!
# Exercise 16.4.3

"A computational introduction to number theory and algebra", §16.4 (*Polynomial evaluation*),
printed there as EXERCISE 16.3:

> Show that the only `ℝ`-algebra homomorphisms from `ℂ` into itself are the identity map and the
> complex conjugation map.
-/

/-- Exercise 16.4.3: every `ℝ`-algebra endomorphism of `ℂ` is either the identity
the identity `AlgHom.id ℝ ℂ` or complex conjugation `Complex.conjAe`, viewed as an
`ℝ`-algebra homomorphism. -/
public theorem Exercise_16_4_3 (f : ℂ →ₐ[ℝ] ℂ) :
    f = AlgHom.id ℝ ℂ ∨ f = (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) := sorry

/-- Function-level form of Exercise 16.4.3: an `ℝ`-algebra endomorphism of `ℂ` is pointwise the
identity or pointwise complex conjugation `starRingEnd ℂ`. -/
public theorem Exercise_16_4_3_apply (f : ℂ →ₐ[ℝ] ℂ) :
    (∀ z : ℂ, f z = z) ∨ ∀ z : ℂ, f z = starRingEnd ℂ z := sorry
