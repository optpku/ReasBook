/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt
public import Mathlib.Data.Complex.Basic

/-!
# Example 16.7.3: factorization depends on the coefficient domain

Source (printed as Example 16.14, continuing Example 16.7.2): the polynomials
`f = X ^ 2 - 2` and `g = X ^ 3 - 2` factor into irreducibles over `ℝ` as
`f = (X - Real.sqrt 2) * (X + Real.sqrt 2)` and
`g = (X - realCbrt 2) * (X ^ 2 + realCbrt 2 * X + realCbrt 2 ^ 2)`,
while over `ℂ` the polynomial `g` factors further into
`(X - realCbrt 2) * (X - realCbrt 2 * ω) * (X - realCbrt 2 * ω̄)`, with `ω` and `ω̄` the two
nontrivial cube roots of unity, written as `(1 + i * Real.sqrt 3) / 2` and
`(1 - i * Real.sqrt 3) / 2`.
-/

@[expose] public section

open Polynomial

namespace Ch16.Example_16_7_3

/-- Example 16.7.3 (1): viewed over `ℝ`, `f = X ^ 2 - 2` factors as
`(X - Real.sqrt 2) * (X + Real.sqrt 2)`. (The source prints this example as Example 16.14.) -/
theorem example_16_7_3_X_sq_sub_two_factorization :
    (X ^ 2 - C (2 : ℝ) : ℝ[X]) = (X - C (Real.sqrt 2)) * (X + C (Real.sqrt 2)) := sorry

/-- Example 16.7.3 (2): viewed over `ℝ`, `g = X ^ 3 - 2` factors as
`(X - realCbrt 2) * (X ^ 2 + realCbrt 2 * X + realCbrt 2 ^ 2)`. (The source prints this example
as Example 16.14.) -/
theorem example_16_7_3_X_cube_sub_two_factorization_real :
    (X ^ 3 - C (2 : ℝ) : ℝ[X]) = (X - C (Ch16.Exercise_16_10_3.realCbrt 2)) *
      (X ^ 2 + C (Ch16.Exercise_16_10_3.realCbrt 2) * X +
        C ((Ch16.Exercise_16_10_3.realCbrt 2) ^ 2)) := sorry

/-- Example 16.7.3 (3): viewed over `ℂ`, `g = X ^ 3 - 2` factors as
`(X - Ch16.Exercise_16_10_3.realCbrt 2) *
(X - Ch16.Exercise_16_10_3.realCbrt 2 * ((1 + Complex.I * Complex.ofReal (Real.sqrt 3)) / 2)) *
(X - Ch16.Exercise_16_10_3.realCbrt 2 * ((1 - Complex.I * Complex.ofReal (Real.sqrt 3)) / 2))`,
where `Ch16.Exercise_16_10_3.realCbrt 2` denotes the real cube root of `2` embedded into `ℂ`
and `(1 ± Complex.I * Complex.ofReal (Real.sqrt 3)) / 2` are the nontrivial cube roots of unity.
(The source prints this example as Example 16.14.) -/
theorem example_16_7_3_X_cube_sub_two_factorization_complex :
    (X ^ 3 - C (2 : ℂ) : ℂ[X]) = (X - C (Ch16.Exercise_16_10_3.realCbrt 2 : ℂ)) *
      (X - C ((Ch16.Exercise_16_10_3.realCbrt 2 : ℂ) *
        ((1 + Complex.I * Complex.ofReal (Real.sqrt 3)) / 2))) *
      (X - C ((Ch16.Exercise_16_10_3.realCbrt 2 : ℂ) *
        ((1 - Complex.I * Complex.ofReal (Real.sqrt 3)) / 2))) := sorry

/-- Example 16.7.3 (4): over `ℝ` the displayed factor
`X ^ 2 + Ch16.Exercise_16_10_3.realCbrt 2 * X + (Ch16.Exercise_16_10_3.realCbrt 2) ^ 2` of
`g = X ^ 3 - 2` is irreducible. (The source prints this example as Example 16.14.) -/
theorem example_16_7_3_real_irreducible_quadratic :
    Irreducible (((X ^ 2 + C (Ch16.Exercise_16_10_3.realCbrt 2) * X +
      C ((Ch16.Exercise_16_10_3.realCbrt 2) ^ 2)) : ℝ[X])) := sorry

/-- Example 16.7.3 (5): over `ℝ` the displayed factors `X - Real.sqrt 2` and `X + Real.sqrt 2`
of `f = X ^ 2 - 2` are irreducible. (The source prints this example as Example 16.14.) -/
theorem example_16_7_3_real_irreducible_X_sq_sub_two :
    Irreducible ((X - C (Real.sqrt 2) : ℝ[X])) ∧
      Irreducible ((X + C (Real.sqrt 2) : ℝ[X])) := sorry

end Ch16.Example_16_7_3
