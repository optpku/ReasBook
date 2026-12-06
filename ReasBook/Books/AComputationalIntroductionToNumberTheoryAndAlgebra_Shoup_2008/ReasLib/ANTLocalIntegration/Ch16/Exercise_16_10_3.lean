/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt

/-!
# Exercise 16.10.3: degrees of `ℚ⟮√2, ∛2⟯` and `ℚ⟮√2 + ∛2⟯`

Source (Shoup, Exercise 16.12).  The source records that `Real.sqrt 2` and `realCbrt 2` are
algebraic over `ℚ` with degrees `2` and `3`, and asks for

`(ℚ⟮Real.sqrt 2, realCbrt 2⟯ : ℚ) = (ℚ⟮Real.sqrt 2 + realCbrt 2⟯ : ℚ) = 6`.

The concrete real cube root `realCbrt` and its value/minpoly facts are owned by
`Ch16.Exercise_16_10_3_Cbrt`.  The two degree equalities are stated atomically below.
-/

@[expose] public section

open IntermediateField

namespace Ch16.Exercise_16_10_3

/-- Exercise 16.10.3 (1): `(ℚ⟮Real.sqrt 2, realCbrt 2⟯ : ℚ) = 6`, i.e.
`(ℚ[√2, ∛2] : ℚ) = 6`. The proof uses `IntermediateField.adjoin.finrank` together with the
integrality and minimal-polynomial facts for `Real.sqrt 2` and `realCbrt 2` from
`Ch16.Exercise_16_10_3_Cbrt`. -/
theorem degree_adjoin_sqrt_two_cbrt_two :
    Module.finrank ℚ (ℚ⟮Real.sqrt 2, realCbrt 2⟯ : IntermediateField ℚ ℝ) = 6 := sorry

/-- Exercise 16.10.3 (2): `(ℚ⟮Real.sqrt 2 + realCbrt 2⟯ : ℚ) = 6`, i.e.
`(ℚ[√2 + ∛2] : ℚ) = 6`. The proof uses the minimal-polynomial degree of the sum
`Real.sqrt 2 + realCbrt 2`, which is integral over `ℚ`. -/
theorem degree_adjoin_sqrt_two_add_cbrt_two :
    Module.finrank ℚ (ℚ⟮Real.sqrt 2 + realCbrt 2⟯ : IntermediateField ℚ ℝ) = 6 := sorry

end Ch16.Exercise_16_10_3
