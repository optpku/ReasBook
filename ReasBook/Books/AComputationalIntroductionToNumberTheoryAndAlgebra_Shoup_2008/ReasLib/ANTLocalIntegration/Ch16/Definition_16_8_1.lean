/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_7_3
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Definition 16.8.1: multiplicative inverse modulo `f`

Source (Shoup, §16.4, p. 435). For `g, f ∈ F[X]` with `f ≠ 0`, a polynomial `z ∈ F[X]` is a
multiplicative inverse of `g` modulo `f` if `g * z ≡ 1 (mod f)`. Shoup cites two consequences of
Theorem 16.18 (formalized as `Ch16/Theorem_16_8_2.lean`): such an inverse exists if and only if
`gcd(g, f) = 1`, and when it exists it is unique modulo `f`.

Translation. The congruence `g * z ≡ 1 (mod f)` is `Ch16.PolynomialModEq f (g * z) 1`, i.e.
`SModEq` over the principal ideal `Ideal.span {f}`. The relation is defined for an arbitrary
commutative ring (as is `Ch16.PolynomialModEq`); the field hypotheses `[DecidableEq F]` and
`f ≠ 0` are carried explicitly on the consequences involving the monic-normalized gcd. Being
invertible modulo `f` is a `Prop`-valued relation on supplied representatives: no chosen inverse,
no gcd normalization and no bundled witness type is introduced. The quotient bridge below
states that `IsMulInverseMod g z f` is equivalent to the class of `g * z` being `1` in
`R[X] ⧸ Ideal.span {f}`.

Mathlib's `EuclideanDomain.gcd` is only determined up to units, so the field-level consequences
are stated in unit-tolerant form: existence of an inverse is equivalent to `gcd(g, f) ∣ 1` (the
unit-tolerant reading of Shoup's `gcd(g, f) = 1`), and an existing inverse is unique modulo `f`
with no further gcd hypothesis. These are thin specialisations of `Ch16.solvable_iff_gcd_dvd`
(with `h := 1`) and `Ch16.mul_modEq_iff`, rather than new competing owners.
-/

@[expose] public section

open Polynomial

namespace Polynomial

variable {R : Type u} [CommRing R]

/-- Definition 16.8.1 (Shoup, §16.4, p. 435). A polynomial `z` is a multiplicative inverse of `g`
modulo `f` when `g * z ≡ 1 (mod f)`, that is, when `g * z` is congruent to `1` modulo the
principal ideal `Ideal.span {f}`. -/
def IsMulInverseMod (g z f : R[X]) : Prop :=
  Ch16.PolynomialModEq f (g * z) 1

/-- The defining congruence of `IsMulInverseMod` in `SModEq` form. -/
theorem isMulInverseMod_iff (g z f : R[X]) :
    IsMulInverseMod g z f ↔ g * z ≡ 1 [SMOD Ideal.span ({f} : Set R[X])] :=
  sorry

/-- The defining congruence of `IsMulInverseMod` as divisibility: `f ∣ g * z - 1`. -/
theorem isMulInverseMod_iff_dvd (g z f : R[X]) :
    IsMulInverseMod g z f ↔ f ∣ g * z - 1 :=
  sorry

/-- Multiplicative inversion modulo `f` is symmetric in the two factors: an inverse of `g` modulo
`f` is also a `g` modulo `f`. -/
theorem IsMulInverseMod.comm {g z f : R[X]} (h : IsMulInverseMod g z f) :
    IsMulInverseMod z g f :=
  sorry

/-- The relation `IsMulInverseMod` depends only on `g` modulo `f`. -/
theorem IsMulInverseMod.congr_left {g₁ g₂ z f : R[X]}
    (h : Ch16.PolynomialModEq f g₁ g₂) :
    IsMulInverseMod g₁ z f ↔ IsMulInverseMod g₂ z f :=
  sorry

/-- The relation `IsMulInverseMod` depends only on `z` modulo `f`. -/
theorem IsMulInverseMod.congr_right {g z₁ z₂ f : R[X]}
    (h : Ch16.PolynomialModEq f z₁ z₂) :
    IsMulInverseMod g z₁ f ↔ IsMulInverseMod g z₂ f :=
  sorry

/-- The relation `IsMulInverseMod g z f` holds precisely when the class of the product `g * z`
is the unit `1` of the quotient ring `R[X] ⧸ Ideal.span {f}`. -/
theorem isMulInverseMod_iff_mk_eq_one (g z f : R[X]) :
    IsMulInverseMod g z f ↔
      Ideal.Quotient.mk (Ideal.span ({f} : Set R[X])) (g * z) = 1 :=
  sorry

/-- The quotient-class product of the two factors of an `IsMulInverseMod` witness is a unit of
`R[X] ⧸ Ideal.span {f}`. Unlike a one-sided claim on the class of `g` or of `z`, this two-class
statement is valid over an arbitrary commutative ring. -/
theorem isMulInverseMod_isUnit_mk_mul (g z f : R[X]) (h : IsMulInverseMod g z f) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({f} : Set R[X])) g *
      Ideal.Quotient.mk (Ideal.span ({f} : Set R[X])) z) :=
  sorry

end Polynomial

namespace Ch16

variable {F : Type u} [Field F]

/-- Definition 16.8.1 (1), first cited consequence of Theorem 16.18 (Theorem 16.8.2 (i)). For
`g, f ∈ F[X]` with `f ≠ 0`, `g` has a multiplicative inverse modulo `f` if and only if
`gcd(g, f) ∣ 1`. For the unit-determined `EuclideanDomain.gcd` of mathlib this is the
unit-tolerant form of Shoup's `gcd(g, f) = 1`, which holds without a monic normalization. -/
theorem exists_isMulInverseMod_iff_gcd_dvd_one [DecidableEq F] (g f : F[X]) (hf : f ≠ 0) :
    (∃ z : F[X], Polynomial.IsMulInverseMod g z f) ↔
      EuclideanDomain.gcd g f ∣ 1 :=
  sorry

/-- Existence in the book's monic-or-zero gcd normalization (PDF p. 453). -/
theorem exists_isMulInverseMod_iff_normalizedGCD_eq_one [DecidableEq F]
    (g f : F[X]) (hf : f ≠ 0) :
    (∃ z : F[X], Polynomial.IsMulInverseMod g z f) ↔
      Polynomial.normalizedGCD g f = 1 := sorry

/-- Definition 16.8.1 (2), second cited consequence of Theorem 16.18 (Theorem 16.8.2 (iii)). For
`g, f ∈ F[X]` with `f ≠ 0`, the multiplicative inverse of `g` modulo `f`, if it exists, is
uniquely determined modulo `f`: any two inverses are congruent modulo `f`. No gcd hypothesis is
needed beyond the existence of both inverses. -/
theorem isMulInverseMod_unique (g z z' f : F[X]) (hf : f ≠ 0)
    (hz : Polynomial.IsMulInverseMod g z f) (hz' : Polynomial.IsMulInverseMod g z' f) :
    PolynomialModEq f z z' :=
  sorry

end Ch16

end
