/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.FieldTheory.Minpoly.Field

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt

/-!
# Example 16.9.1: minimal polynomials of `√2` and `∛2`

The source passage, numbered `Example 16.9.1` in the item metadata and printed as Example 16.17,
states that `X ^ 2 - 2` is the minimal polynomial of `Real.sqrt 2` over `ℚ`, and that
`X ^ 3 - 2` is the minimal polynomial of the real cube root of `2` over `ℚ`.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- The polynomial `X ^ 2 - 2` is irreducible over `ℚ`. -/
theorem example_16_9_1_X_sq_sub_two_irreducible : Irreducible (X ^ 2 - C (2 : ℚ)) := by
  rw [← Exercise_16_10_3.minpoly_sqrt_two]
  exact minpoly.irreducible Exercise_16_10_3.isIntegral_sqrt_two

/-- Example 16.9.1 (1): the minimal polynomial of `Real.sqrt 2` over `ℚ` is `X ^ 2 - 2`. -/
theorem example_16_9_1_sqrt_two_minpoly : minpoly ℚ (Real.sqrt 2) = X ^ 2 - C (2 : ℚ) :=
  Exercise_16_10_3.minpoly_sqrt_two

/-- Example 16.9.1 (2): the minimal polynomial of the real cube root
`Ch16.Exercise_16_10_3.realCbrt 2 = 2 ^ (1 / 3 : ℝ)`, that is, `∛2`, over `ℚ` is `X ^ 3 - 2`. -/
theorem example_16_9_1_cbrt_two_minpoly :
    minpoly ℚ (Ch16.Exercise_16_10_3.realCbrt 2) = X ^ 3 - C (2 : ℚ) :=
  Exercise_16_10_3.minpoly_realCbrt_two

end Ch16
