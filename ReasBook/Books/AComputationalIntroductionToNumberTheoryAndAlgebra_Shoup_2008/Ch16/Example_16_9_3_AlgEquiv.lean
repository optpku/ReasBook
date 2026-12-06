/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.Minpoly.Finite
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Field.Rat
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_10_3_Cbrt
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_9_3_Irreducible
/-!
# The `ℚ`-algebra isomorphisms `ℚ[X] / (X ^ 2 - 2) ≃ₐ[ℚ] ℚ[√2]` and `ℚ[X] / (X ^ 3 - 2) ≃ₐ[ℚ] ℚ[∛2]`

For Example 16.9.3 (source Example 16.17): the concrete quotient-modulus algebra equivalences,
built from `minpoly.equivAdjoin` and `AdjoinRoot.algEquivOfEq`, together with thin
minimal-polynomial-modulus bridges.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- `Real.sqrt 2` is a root of `X ^ 2 - 2` as a polynomial over `ℚ`. -/
theorem sqrtTwo_aeval : aeval (Real.sqrt 2) (X ^ 2 - C (2 : ℚ)) = 0 := sorry

/-- `∛2 = Exercise_16_10_3.realCbrt 2` is a root of `X ^ 3 - 2` as a polynomial over `ℚ`. -/
theorem cbrtTwo_aeval :
    aeval (Exercise_16_10_3.realCbrt 2) (X ^ 3 - C (2 : ℚ)) = 0 := sorry

/-- `X ^ 2 - 2` is the minimal polynomial of `Real.sqrt 2` over `ℚ`: `√2` is a root, so
`minpoly ℚ √2 ∣ X ^ 2 - 2`, and `X ^ 2 - 2` is irreducible over `ℚ` (Example 16.13), so the
two monic polynomials are equal. -/
theorem sqrtTwo_minpoly_eq : minpoly ℚ (Real.sqrt 2) = X ^ 2 - C (2 : ℚ) := sorry

/-- `X ^ 3 - 2` is the minimal polynomial of `∛2 = Exercise_16_10_3.realCbrt 2` over `ℚ`:
`∛2` is a root, so `minpoly ℚ ∛2 ∣ X ^ 3 - 2`, and `X ^ 3 - 2` is irreducible over `ℚ`, so the
two monic polynomials are equal. -/
theorem cbrtTwo_minpoly_eq :
    minpoly ℚ (Exercise_16_10_3.realCbrt 2) = X ^ 3 - C (2 : ℚ) := sorry

/-- The `ℚ`-algebra `ℚ[X] / (minpoly ℚ √2)` is isomorphic to `ℚ[√2]`. -/
noncomputable def sqrtTwoMinpolyAlgEquiv :
    AdjoinRoot (minpoly ℚ (Real.sqrt 2)) ≃ₐ[ℚ] Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) :=
  minpoly.equivAdjoin (Exercise_16_10_3.isIntegral_sqrt_two)

/-- The `ℚ`-algebra `ℚ[X] / (X ^ 2 - 2)` is isomorphic to `ℚ[√2]`, the source's
"`ℚ[√2] ≃ₐ[ℚ] ℚ[X] / (X ^ 2 - 2)`". -/
noncomputable def sqrtTwoQuotientAlgEquiv :
    AdjoinRoot (X ^ 2 - C (2 : ℚ)) ≃ₐ[ℚ] Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) :=
  ((AdjoinRoot.algEquivOfEq ℚ (minpoly ℚ (Real.sqrt 2)) (X ^ 2 - C (2 : ℚ))
      sqrtTwo_minpoly_eq).symm :
        AdjoinRoot (X ^ 2 - C (2 : ℚ)) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ (Real.sqrt 2))).trans
    sqrtTwoMinpolyAlgEquiv

/-- The minpoly-modulus version of `sqrtTwoQuotientAlgEquiv`, with the source's orientation
`ℚ[√2] ≃ₐ[ℚ] ℚ[X] / (X ^ 2 - 2)`. -/
noncomputable def sqrtTwoAdjoinAlgEquiv :
    Algebra.adjoin ℚ ({Real.sqrt 2} : Set ℝ) ≃ₐ[ℚ] AdjoinRoot (minpoly ℚ (Real.sqrt 2)) :=
  sqrtTwoMinpolyAlgEquiv.symm

/-- The `ℚ`-algebra `ℚ[X] / (minpoly ℚ ∛2)` is isomorphic to `ℚ[∛2]`. -/
noncomputable def cbrtTwoMinpolyAlgEquiv :
    AdjoinRoot (minpoly ℚ (Exercise_16_10_3.realCbrt 2)) ≃ₐ[ℚ] Algebra.adjoin ℚ
      ({Exercise_16_10_3.realCbrt 2} : Set ℝ) :=
  minpoly.equivAdjoin (Exercise_16_10_3.isIntegral_realCbrt_two)

/-- The `ℚ`-algebra `ℚ[X] / (X ^ 3 - 2)` is isomorphic to `ℚ[∛2]`. -/
noncomputable def cbrtTwoQuotientAlgEquiv :
    AdjoinRoot (X ^ 3 - C (2 : ℚ)) ≃ₐ[ℚ] Algebra.adjoin ℚ
      ({Exercise_16_10_3.realCbrt 2} : Set ℝ) :=
  ((AdjoinRoot.algEquivOfEq ℚ (minpoly ℚ (Exercise_16_10_3.realCbrt 2)) (X ^ 3 - C (2 : ℚ))
      cbrtTwo_minpoly_eq).symm :
        AdjoinRoot (X ^ 3 - C (2 : ℚ)) ≃ₐ[ℚ]
          AdjoinRoot (minpoly ℚ (Exercise_16_10_3.realCbrt 2))).trans cbrtTwoMinpolyAlgEquiv

/-- The minpoly-modulus version of `cbrtTwoQuotientAlgEquiv`, with the source's orientation
`ℚ[∛2] ≃ₐ[ℚ] ℚ[X] / (X ^ 3 - 2)`. -/
noncomputable def cbrtTwoAdjoinAlgEquiv :
    Algebra.adjoin ℚ ({Exercise_16_10_3.realCbrt 2} : Set ℝ) ≃ₐ[ℚ]
      AdjoinRoot (minpoly ℚ (Exercise_16_10_3.realCbrt 2)) :=
  cbrtTwoMinpolyAlgEquiv.symm

end Ch16
