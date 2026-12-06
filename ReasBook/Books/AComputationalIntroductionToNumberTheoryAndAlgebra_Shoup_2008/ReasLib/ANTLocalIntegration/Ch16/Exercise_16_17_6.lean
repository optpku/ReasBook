/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Localization.NumDen
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_4

/-!
# Exercise 16.17.6

Source (*A Computational Introduction to Number Theory and Algebra*, `EXERCISE 16.32`, catalogued
here as `Exercise 16.17.6`):

> Let `D` be a UFD and `F` its field of fractions. Show that
> (a) every element `x ∈ F` can be expressed as `x = a/b`, where `a, b ∈ D` are relatively prime,
> and
> (b) that if `x = a/b` for `a, b ∈ D` relatively prime, then for any other
> `a', b' ∈ D` with `x = a'/b'`, we have `a' = c a` and `b' = c b` for some `c ∈ D`.

Translation. The fraction field is modelled by an explicit `D`-algebra `K` with
`[IsFractionRing D K]`, as in mathlib's `Mathlib.RingTheory.Localization.NumDen` (the canonical
`FractionRing D` supplies these instances). The quotient `a/b` with `b ≠ 0` is
`IsLocalization.mk' K a b`, whose denominator is carried by `nonZeroDivisors D`; this carrier is the
translation of the source's side condition `b ≠ 0`. "Relatively prime" is mathlib's `IsRelPrime`,
matching `Ch16.Definition_16_17_4`'s common-divisor wording via
`Ch16.isRelPrime_iff_no_common_divisor`.

Clause (a) restates mathlib's `IsFractionRing.exists_reduced_fraction` in the source shape. Clause
(b) is not covered verbatim by mathlib: `num_den_unique` produces only a pair of `Associated`
conclusions, weaker than a single common multiplier `c`; the bridge theorem below states the
source's uniform conclusion directly.
-/

public section

open IsFractionRing IsLocalization

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]

variable {K : Type v} [Field K] [Algebra D K] [IsFractionRing D K]

/-!
## Exercise 16.17.6 (1)

EXERCISE 16.32(a): every `x : K` is a quotient of relatively prime elements of `D`, i.e. there are
`a : D` and `b : nonZeroDivisors D` with `IsRelPrime a b` and `IsLocalization.mk' K a b = x`.
-/
/-- **Exercise 16.17.6 (1)** (source `EXERCISE 16.32(a)`): every element `x` of the fraction field
`K` of the UFD `D` is a quotient `a/b` of relatively prime elements, with `b` a nonzero divisor. -/
theorem IsFractionRing.exists_reduced_fraction_of_ufd (x : K) :
    ∃ (a : D) (b : nonZeroDivisors D), IsRelPrime a b ∧ mk' K a b = x := sorry

/-- Source `EXERCISE 16.32(b)`, catalogued as `Exercise 16.17.6 (2)`: if
`mk' K a b = mk' K a' b'` with `IsRelPrime a b`, then there is a single `c : D` with
`a' = c * a` and `b' = c * b`, for some `c ∈ D` (which may be zero when `x = 0`). The common denominator `b` is relatively prime to `a`, and both
quotients are equal to the same `x`; the multiplier `c` is an element of `D`, not of `K`. -/
theorem IsFractionRing.exists_common_mul_of_isRelPrime
    (x : K) (a a' : D) (b b' : nonZeroDivisors D) (pr : IsRelPrime a b)
    (h : mk' K a b = x) (h' : mk' K a' b' = x) :
    ∃ c : D, a' = c * a ∧ b' = c * b := sorry

/-!
Canonical reduced-fraction API behind the statement above: the canonical pair `(num D x, den D x)`
is relatively prime, represents `x`, and any reduced representation is associated to it in both
coordinates (up to units only, which is why it does not supply the source's single `c`).
-/
#check @IsFractionRing.mk'_num_den'
#check @IsFractionRing.num_den_reduced
#check @IsFractionRing.num_den_unique

end
