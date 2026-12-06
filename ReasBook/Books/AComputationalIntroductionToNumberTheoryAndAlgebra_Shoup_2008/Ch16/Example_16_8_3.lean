/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_8_3_XsqAddOne
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_8_3_Complex

/-!
# Example 16.8.3: `X ^ 2 + 1` is irreducible over `ℝ` and `ℂ` is `ℝ[X] / (X ^ 2 + 1)`

The real-root obstruction, the irreducibility of `X ^ 2 + 1`, and the quotient-field fact live in
`Ch16/Example_16_8_3_XsqAddOne.lean`; the concrete ring equivalence with `ℂ` lives in
`Ch16/Example_16_8_3_Complex.lean`. The labeled entries are the atomic statements of the source.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- Example 16.8.3 (1): a real number `x` is a root of `X ^ 2 + 1` exactly when `x ^ 2 = -1`;
since `-1` is not a square of any real number, `X ^ 2 + 1` has no real root. -/
theorem example_16_8_3_no_real_root (x : ℝ) :
    ((X : ℝ[X]) ^ 2 + 1).eval x = 0 ↔ x ^ 2 = -1 :=
  example_16_8_3_xsqAddOne_eval_eq_zero x

/-- Example 16.8.3 (1): the polynomial `X ^ 2 + 1` is irreducible over `ℝ`. -/
theorem example_16_8_3_irreducible : Irreducible ((X : ℝ[X]) ^ 2 + 1) :=
  example_16_8_3_xsqAddOne_irreducible

/-- Example 16.8.3 (2): the quotient ring `ℝ[X] / (X ^ 2 + 1)` is a field. -/
theorem example_16_8_3_quotientField :
    IsField (ℝ[X] ⧸ Ideal.span ({((X : ℝ[X]) ^ 2 + 1)} : Set ℝ[X])) :=
  example_16_8_3_xsqAddOne_quotientField

/-- Example 16.8.3: the field `ℝ[X] / (X ^ 2 + 1)` is identified with `ℂ`, via evaluation at
`Complex.I`, recovering the source's statement `ℂ = ℝ[X] / (X ^ 2 + 1)`. -/
noncomputable def example_16_8_3_equivComplex :
    (ℝ[X] ⧸ Ideal.span ({((X : ℝ[X]) ^ 2 + 1)} : Set ℝ[X])) ≃+* ℂ :=
  example_16_8_3_xsqAddOne_equivComplex

/-- Example 16.8.3: the identification with `ℂ` sends the class of a polynomial `p` modulo
`X ^ 2 + 1` to `p.eval₂ Complex.ofRealHom Complex.I`. -/
theorem example_16_8_3_equivComplex_mk (p : ℝ[X]) :
    example_16_8_3_equivComplex (Ideal.Quotient.mk _ p)
      = p.eval₂ Complex.ofRealHom Complex.I :=
  example_16_8_3_xsqAddOne_equivComplex_apply p

end Ch16
