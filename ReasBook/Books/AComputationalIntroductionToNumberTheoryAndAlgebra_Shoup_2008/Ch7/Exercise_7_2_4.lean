/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.CharP.IntegralDomain

/-!
# Exercise 7.2.4: `m * a = 0` in an integral domain

Shoup, §7.1.2, Exercise 7.6 (carried under this item's label `Exercise 7.2.4`): if `D` is an
integral domain, `m ∈ ℤ`, and `a ∈ D`, then `m * a = 0` if and only if `m` is a multiple of the
characteristic of `D`, or `a = 0`.

Translation: the source's "characteristic of `D`" is mathlib's canonical `CharP D p` owner (with
`ringChar D` the canonical value); "`m` is a multiple of the characteristic" becomes the canonical
divisibility `(p : ℤ) ∣ m`, matching `CharP.intCast_eq_zero_iff`, and "`m * a = 0`" is the `ℤ`-cast
product `(m : D) * a`. The reusable product criterion is owned by the shared module
`ReasLib.Algebra.CharP.IntegralDomain` as `CharP.mul_eq_zero_iff_char_dvd_or_eq_zero`; the checks
below connect the source statement to that owner and to the canonical `CharP` and `ringChar` API.
-/

/- Exercise 7.2.4: for an integral domain `D` of characteristic `p`, an integer `m`, and `a ∈ D`,
the product `(m : D) * a` vanishes exactly when `m` is a multiple of the characteristic of `D`,
`(p : ℤ) ∣ m`, or `a = 0`. -/
#check @CharP.mul_eq_zero_iff_char_dvd_or_eq_zero

-- Canonical mathlib owners and source-facing bridges reused by Exercise 7.2.4.
#check @CharP.intCast_eq_zero_iff
#check @CharP.cast_eq_zero_iff
#check @ringChar.spec
#check @IsDomain
#check @zsmul_eq_mul
