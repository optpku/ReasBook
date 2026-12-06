/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Quotient

/-!
# The step-5 congruence of Algorithm AKS (Shoup §21.2)

This module owns the reusable step-5 congruence test `AKS.aksCongruence` of Algorithm AKS
(Shoup §21.2, Fig. 21.1): `j` passes when `(X + j)^n` and `X^n + j` have the same image in the
quotient ring `ZMod n[X] ⧸ (X^r − 1)`. It is imported by the algorithm module
`Ch21.Theorem_21_3_4_AksProcedure` and by the reduction bridge `Ch21.Remark_21_3_2`.
-/

public section

namespace AKS

/-- The step-5 congruence test of Algorithm AKS: `j` passes when `(X + j)^n` and `X^n + j` have the
same image in the quotient ring `ZMod n[X] ⧸ (X^r − 1)`, i.e. they are congruent modulo
`X^r − 1` in `ZMod n[X]`. -/
def aksCongruence (n r j : ℕ) : Prop :=
  Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n))))
      ((Polynomial.X + Polynomial.C (j : ZMod n)) ^ n)
    = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n))))
      (Polynomial.X ^ n + Polynomial.C (j : ZMod n))

end AKS

end
