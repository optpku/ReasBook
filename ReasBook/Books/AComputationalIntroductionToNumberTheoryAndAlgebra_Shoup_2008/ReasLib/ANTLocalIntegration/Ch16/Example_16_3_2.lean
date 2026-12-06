/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Complex.Basic

/-!
# Example 16.3.2

"A computational introduction to number theory and algebra", §16.3 (*R-algebra homomorphisms*),
printed there as Example 16.9:

> Since `ℂ` contains `ℝ` as a subring, we may naturally view `ℂ` as an `ℝ`-algebra via inclusion.
> The complex conjugation map on `ℂ` that sends `a + bi` to `a - bi`, for `a, b ∈ ℝ`, is an
> `ℝ`-algebra automorphism on `ℂ`.

Both clauses are canonical mathlib facts: the `ℝ`-algebra structure is `Complex.instAlgebra`
(with `algebraMap ℝ ℂ` the inclusion of `ℝ`), and the conjugation automorphism is the bundled
`Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ`, whose underlying function is `Complex.conj`.
-/

public section

namespace Complex

/- Example 16.3.2 (1): with `ℂ` viewed as an `ℝ`-algebra via the inclusion `algebraMap ℝ ℂ`,
complex conjugation is the `ℝ`-algebra automorphism `Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ`. -/
#check (Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ)

/--
Example 16.3.2 (2), the underlying function of the `ℝ`-algebra automorphism `Complex.conjAe`
is complex conjugation `starRingEnd ℂ`.
-/
theorem example_16_3_2_conjAe_apply (z : ℂ) :
    Complex.conjAe z = starRingEnd ℂ z := sorry

/--
Example 16.3.2 (3), in coordinates: for `a b : ℝ`, conjugation sends `a + bi` to `a - bi`.
-/
theorem example_16_3_2_conj_coords (a b : ℝ) :
    Complex.conjAe ((a : ℂ) + (b : ℂ) * I) = (a : ℂ) - (b : ℂ) * I := sorry

/--
Example 16.3.2 (4), the inclusion `ℝ → ℂ` used to view `ℂ` as an `ℝ`-algebra is
`algebraMap ℝ ℂ`, namely the coercion of real numbers.
-/
theorem example_16_3_2_algebraMap_eq_coe (r : ℝ) :
    algebraMap ℝ ℂ r = (r : ℂ) := sorry

end Complex

end
