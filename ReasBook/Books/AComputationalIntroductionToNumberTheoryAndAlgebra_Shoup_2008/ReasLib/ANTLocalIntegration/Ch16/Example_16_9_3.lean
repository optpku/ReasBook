/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3_Irreducible
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3_Conj
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3_AlgEquiv
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3_PowerBasis

/-!
# Example 16.9.3: `√2` and `∛2` over `ℚ`

"A computational introduction to number theory and algebra", §16.5 (*Minimal polynomials*),
Example 16.17: `X ^ 2 - 2` is the minimal polynomial of `Real.sqrt 2` over `ℚ` and
`X ^ 3 - 2` is the minimal polynomial of `realCbrt 2` over `ℚ`. Hence `ℚ[√2]` is isomorphic as a
`ℚ`-algebra to `ℚ[X] / (X ^ 2 - 2)`, is a field of dimension `2` over `ℚ`, and every element
`a + b√2` (`a, b : ℚ`, `c = a ^ 2 - 2 * b ^ 2 ≠ 0`) has inverse
`(a/c) + (b/c)√2`; likewise `ℚ[∛2]` is a field of dimension `3` over `ℚ` in which every
element is uniquely `a + b∛2 + c∛4`.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- Example 16.9.3 (1): the minimal polynomial of `Real.sqrt 2` over `ℚ` is `X ^ 2 - 2`,
because `√2` is a root and `X ^ 2 - 2` is irreducible over `ℚ`. -/
theorem example_16_9_3_minpoly_sqrt_two : minpoly ℚ (Real.sqrt 2) = X ^ 2 - C (2 : ℚ) :=
  sqrtTwo_minpoly_eq

/-- Example 16.9.3 (2): the minimal polynomial of `∛2 = Exercise_16_10_3.realCbrt 2` over `ℚ`
is `X ^ 3 - 2`, by the same root-and-irreducibility argument. -/
theorem example_16_9_3_minpoly_cbrt_two :
    minpoly ℚ (Exercise_16_10_3.realCbrt 2) = X ^ 3 - C (2 : ℚ) :=
  cbrtTwo_minpoly_eq

/-- Example 16.9.3 (3): `ℚ[√2] ≃ₐ[ℚ] ℚ[X] / (X ^ 2 - 2)`, the concrete quotient by
`X ^ 2 - 2` built via `minpoly.equivAdjoin` and `AdjoinRoot.algEquivOfEq`. -/
noncomputable def example_16_9_3_sqrt_two_algEquiv :
    Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) ≃ₐ[ℚ] AdjoinRoot (X ^ 2 - C (2 : ℚ)) :=
  sqrtTwoQuotientAlgEquiv.symm

/-- Example 16.9.3 (4): the ring `ℚ[√2]` is a field. -/
theorem example_16_9_3_sqrt_two_isField : IsField (Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) :=
  sorry

/-- Example 16.9.3 (5): `ℚ[√2]` has dimension `2` over `ℚ`, via the power basis `1, √2`. -/
theorem example_16_9_3_sqrt_two_finrank :
    Module.finrank ℚ (Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) = 2 := by
  rw [sqrtTwoPowerBasis.finrank, sqrtTwoPowerBasis_dim]

/-- Example 16.9.3 (6): every element of `ℚ[√2]` is uniquely `a + b√2` with `a, b : ℚ`; the
coordinates are the power-basis coordinates in `1, √2`. -/
theorem example_16_9_3_sqrt_two_unique (x : Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ)) :
    ∃! ab : ℚ × ℚ, x = sqrtTwoAdd ab.1 ab.2 := sorry

/-- Example 16.9.3 (7): for `a, b : ℚ` with `c = a ^ 2 - 2 * b ^ 2 ≠ 0`, the element
`a + b√2` has inverse `sqrtTwoConj a b = (a/c) + (b/c)√2` in `ℚ[√2]`, as stated by
`sqrtTwoConj_coe`. -/
theorem example_16_9_3_sqrt_two_inv (a b : ℚ) (h_denom : a ^ 2 - 2 * b ^ 2 ≠ 0) :
    sqrtTwoAdd a b * sqrtTwoConj a b = 1 :=
  sqrtTwoConj_spec a b h_denom

/-- The inverse formula of Example 16.17 for every nonzero coordinate pair.
The conjugate helper records the correction to the printed sign (PDF p. 457). -/
theorem example_16_9_3_sqrt_two_inv_nonzero (a b : ℚ) (hab : ¬ (a = 0 ∧ b = 0)) :
    sqrtTwoAdd a b * sqrtTwoConj a b = 1 :=
  sqrtTwoConj_spec a b (sqrtTwoConj_denom_ne_zero hab)

/-- Example 16.9.3 (8): `ℚ[∛2] ≃ₐ[ℚ] ℚ[X] / (X ^ 3 - 2)`, the concrete quotient by
`X ^ 3 - 2` built via `minpoly.equivAdjoin` and `AdjoinRoot.algEquivOfEq`. -/
noncomputable def example_16_9_3_cbrt_two_algEquiv :
    Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ) ≃ₐ[ℚ]
      AdjoinRoot (X ^ 3 - C (2 : ℚ)) :=
  cbrtTwoQuotientAlgEquiv.symm

/-- Example 16.9.3 (9): `ℚ[∛2]` is a field. -/
theorem example_16_9_3_cbrt_two_isField :
    IsField (Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) := sorry

/-- Example 16.9.3 (10): `ℚ[∛2]` has dimension `3` over `ℚ`, via the power basis
`1, ∛2, ∛4`. -/
theorem example_16_9_3_cbrt_two_finrank :
    Module.finrank ℚ (Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) = 3 := by
  rw [cbrtTwoPowerBasis.finrank, cbrtTwoPowerBasis_dim]

/-- Example 16.9.3 (11): every element of `ℚ[∛2]` is uniquely
`a + b∛2 + c∛4` with `a, b, c : ℚ`, the coordinates in the power basis `1, ∛2, ∛4`. -/
theorem example_16_9_3_cbrt_two_unique
    (x : Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ)) :
    ∃! abc : ℚ × ℚ × ℚ,
      x = cbrtTwoAdd abc.1 abc.2.1 abc.2.2 := sorry

end Ch16
