/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_6_4_NormalForm
public import Mathlib.Data.Complex.Basic

/-!
# The ring comparison `ℝ[X] / (X ^ 2 + 1) ≃+* ℂ`

Bridge layer for Shoup's Definition 7.6.4: the source's remark that `ℂ` and
`ℝ[X] / (X ^ 2 + 1)` are "essentially the same, as rings" is realized as a ring equivalence
`toComplex`, induced by sending real coefficients to their real part and `i` to `Complex.I`. The
companions record the representative and coordinate formulas, so the source's arithmetic rules in
`ℝ[X] / (X ^ 2 + 1)` transport to the usual complex arithmetic.
-/

@[expose] public section

open Polynomial

namespace Ch7

namespace Definition_7_6_4

/-- The ring map `ℝ[X] →+* ℂ` given by evaluation at the imaginary unit `Complex.I`. -/
noncomputable def evalAtI : ℝ[X] →+* ℂ :=
  Polynomial.eval₂RingHom Complex.ofRealHom Complex.I

/-- Evaluation at `Complex.I` sends `X` to `Complex.I`. -/
theorem evalAtI_X : evalAtI X = Complex.I := sorry

/-- Evaluation at `Complex.I` sends the constants `C r` to the real number `r`. -/
theorem evalAtI_C (r : ℝ) : evalAtI (C r) = (r : ℂ) := sorry

/-- Evaluation at `Complex.I` sends `X ^ 2 + 1` to `0`. -/
theorem evalAtI_complexPolynomial : evalAtI complexPolynomial = 0 := sorry

/-- Evaluation at `Complex.I` has kernel `span {X ^ 2 + 1}`, mirroring the identification of the
quotient `ℝ[X] / (X ^ 2 + 1)` with `ℂ`. -/
theorem evalAtI_ker : RingHom.ker evalAtI = Ideal.span {complexPolynomial} := sorry

/-- Evaluation at `Complex.I` is surjective: `a + b * I` is the image of `a + b * X`. -/
theorem evalAtI_surjective : Function.Surjective evalAtI := sorry

/-- The source's canonical comparison with `ℂ`: a ring equivalence
`ℝ[X] / (X ^ 2 + 1) ≃+* ℂ`. Since the source identifies the two rings, no equality of types is
asserted; the identification is the ring equivalence itself. -/
noncomputable def toComplexData : ComplexQuotient ≃+* ℂ :=
  RingEquiv.ofBijective
    (AdjoinRoot.lift Complex.ofRealHom Complex.I evalAtI_complexPolynomial)
    sorry

/-- The source's canonical comparison with `ℂ`: a ring equivalence
`ℝ[X] / (X ^ 2 + 1) ≃+* ℂ`, built from the evaluation map `evalAtI`. -/
noncomputable def toComplex : ComplexQuotient ≃+* ℂ := toComplexData

/-- The comparison map sends the class of a real polynomial `p` to its evaluation at
`Complex.I`. -/
theorem toComplex_mk (p : ℝ[X]) :
    toComplex (mkAlgHom p) = p.eval₂ Complex.ofRealHom Complex.I := sorry

/-- The comparison sends the imaginary unit `i` to `Complex.I`. -/
theorem toComplex_i : toComplex i = Complex.I := sorry

/-- The comparison sends real coefficients to real complex numbers. -/
theorem toComplex_realCoef (r : ℝ) : toComplex (realCoef r) = (r : ℂ) := sorry

/-- The source's coordinate comparison: the class `a + b * i` maps to
`a + b * Complex.I`. -/
theorem toComplex_ofPair (p : ℝ × ℝ) :
    toComplex (ofPair p) = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := sorry

/-- The component formula for the comparison map on classes read through the real coordinates
`normalForm`. -/
theorem toComplex_eq_ofReal_mul_i (z : ComplexQuotient) :
    toComplex z = ((normalForm z).1 : ℂ) + ((normalForm z).2 : ℂ) * Complex.I := sorry

end Definition_7_6_4

end Ch7

end
