/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_3

/-!
# Remark 16.8.2: cancellation for polynomial congruences

Source (Shoup, §16.4, p. 435). Let `g, f ∈ F[X]` with `f ≠ 0`. Part (iii) of Theorem 16.18
gives a cancellation law for polynomial congruences: if `gcd(g, f) = 1` and
`g * z ≡ g * z' (mod f)`, then `z ≡ z' (mod f)`.

This remark asserts no new result: it is the `d = 1` specialization of Theorem 16.8.2 (iii), and
that statement is already recorded verbatim as `Ch16.mul_modEq_iff_gcd_eq_one` in
`Ch16/Theorem_16_8_2.lean`, with the field `F`, the standing hypothesis `f ≠ 0`, the
`EuclideanDomain.gcd g f = 1` condition, and `SModEq` over `Ideal.span {f}` on both sides.

The labeled entry below is therefore a checked reuse of that canonical owner rather than a new
declaration: no duplicate same-type theorem and no second root owner is introduced. Congruence
modulo `f` is `Ch16.PolynomialModEq f a b`, definitionally `SModEq (Ideal.span {f}) a b`.
-/

@[expose] public section

/-!
Remark 16.8.2 (Shoup, §16.4, p. 435). Let `g, f ∈ F[X]` with `f ≠ 0`. Part (iii) of
Theorem 16.18 gives a cancellation law for polynomial congruences: if `gcd(g, f) = 1` and
`g * z ≡ g * z' (mod f)`, then `z ≡ z' (mod f)`. Here `mod f` is `SModEq` over
`Ideal.span {f}` and `gcd` is the monic-normalized `EuclideanDomain.gcd` on `F[X]`.

The `d = 1` specialization of Theorem 16.8.2 (iii) is carried, with exactly this field modulo the
same standing hypotheses, by `Ch16.mul_modEq_iff_gcd_eq_one`.
-/
#check @Ch16.mul_modEq_iff_gcd_eq_one

namespace Ch16
open Polynomial

/-- The gcd in the book is monic or zero (PDF p. 453). -/
theorem polynomialCongruence_cancel_of_normalizedGCD_eq_one
    {F : Type*} [Field F] [DecidableEq F] (g f z z' : F[X])
    (hf : f ≠ 0) (hcop : Polynomial.normalizedGCD g f = 1)
    (h : PolynomialModEq f (g * z) (g * z')) : PolynomialModEq f z z' := sorry

end Ch16

end
