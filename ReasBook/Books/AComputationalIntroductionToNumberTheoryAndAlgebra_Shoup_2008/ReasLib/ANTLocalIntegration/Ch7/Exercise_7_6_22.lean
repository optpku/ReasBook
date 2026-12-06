/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.AlgebraMap

open Polynomial

public section

namespace Ch7

/-- Exercise 7.6.22: for a commutative ring `R`, a unit `a ∈ Rˣ` and `b ∈ R`, the map
`ρ : R[X] ⟶ R[X]`, `g ↦ g(a * X + b)`, is a ring automorphism of `R[X]`, realized by the
canonical bundled automorphism `Polynomial.algEquivCMulXAddC (a : R) b`. -/
theorem exercise_7_6_22 {R : Type u} [CommRing R] (a : Rˣ) (b : R) :
    Function.Bijective (Polynomial.algEquivCMulXAddC (a : R) b : R[X] →+* R[X]) := sorry

/- Defining formula: mathlib's `@[simps]` projection `Polynomial.algEquivCMulXAddC_apply` states
that `algEquivCMulXAddC (a : R) b` sends `g` to `g.comp (C (a : R) * X + C b)`. -/
#check @Polynomial.algEquivCMulXAddC_apply

/- Inverse formula: mathlib's `Polynomial.algEquivCMulXAddC_symm_eq` already states that the
inverse is `algEquivCMulXAddC (⅟a) (-⅟a * b)`, i.e. `g ↦ g(a⁻¹ * (X - b))`. -/
#check @Polynomial.algEquivCMulXAddC_symm_eq

end Ch7

end
