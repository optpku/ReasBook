/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Analysis.Real.Sqrt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt

/-!
# Irreducibility of `X ^ 2 - 2` and `X ^ 3 - 2` over `ℚ`

The two rational-polynomial facts used by Example 16.9.3 (source Example 16.17) to identify the
minimal polynomials of `Real.sqrt 2` and `realCbrt 2`, split out as reusable primitives.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- The polynomial `X ^ 2 - 2` over `ℚ` is irreducible. -/
theorem Xsq_sub_two_irreducible : Irreducible (X ^ 2 - C (2 : ℚ)) := sorry

/-- The polynomial `X ^ 3 - 2` over `ℚ` is irreducible. -/
theorem Xcube_sub_two_irreducible : Irreducible (X ^ 3 - C (2 : ℚ)) := sorry

end Ch16
