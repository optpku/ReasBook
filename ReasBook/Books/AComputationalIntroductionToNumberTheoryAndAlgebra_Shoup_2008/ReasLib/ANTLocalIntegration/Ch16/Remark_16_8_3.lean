/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Quotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Remark_16_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Remark_7_2_1

/-!
# Remark 16.8.3: the quotient `E = F[X]/(f)` for `ℓ = 0`, `f` irreducible, `f` reducible

Source (Shoup, §16.4). Let `f ∈ F[X]` with `f ≠ 0`, `ℓ := deg f`, and `E := F[X]/(f)`.

* If `ℓ = 0`, then `E` is trivial (`E` is the zero ring).
* If `f` is irreducible, then `E` is a field: for `g ≢ 0 (mod f)` one has `gcd(g, f) = 1`.
* If `f` is reducible, then `E` is not a field, and not even an integral domain: for any
  non-trivial factor `g ∈ F[X]` of `f`, the class `[g]_f ∈ E` is a zero divisor.

Translation. `E` is the quotient ring `F[X] ⧸ Ideal.span {f}`, and `[g]_f` is
`Ideal.Quotient.mk (Ideal.span {f}) g`. `ℓ = 0` means `f.degree = 0`, i.e. `f` is a non-zero
constant; the trivial ring is expressed as `Subsingleton E`, which together with the ring
structure is exactly "`E` is the zero ring".

"Reducible" is read as "non-unit and not irreducible", i.e. `¬ IsUnit f` and `¬ Irreducible f`
as separate hypotheses. `gcd(g, f) = 1` is stated unit-tolerantly as `gcd(g, f) ∣ 1`.

The zero-divisor vocabulary is the project predicate `Ch7.IsZeroDivisor` (a non-zero element with
a non-zero annihilator). For a factorization `f = g * h` into non-units, `[g]_f * [h]_f = 0`, so
`[g]_f` is a zero divisor; the non-vanishing of `[g]_f` and `[h]_f` is an explicit side
condition `g ≢ 0 (mod f)`, `h ≢ 0 (mod f)`, since `Ch7.IsZeroDivisor` requires a non-zero
zero divisor with a non-zero annihilator.

Plan companions: the canonical quotient-field bridge used by the irreducible clause.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- Remark 16.8.3 (1): if `f ≠ 0` has degree `0` (so `f` is a non-zero constant), then the
quotient `E = F[X]/(f)` is the trivial ring. -/
theorem quotient_subsingleton_of_degree_eq_zero {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0)
    (hdeg : f.degree = 0) : Subsingleton (F[X] ⧸ Ideal.span ({f} : Set F[X])) :=
  sorry

/-- Remark 16.8.3 (2): if `f` is irreducible, then `E = F[X]/(f)` is a field. -/
theorem quotient_isField_of_irreducible {F : Type u} [Field F] {f : F[X]} (hirr : Irreducible f) :
    IsField (F[X] ⧸ Ideal.span ({f} : Set F[X])) :=
  sorry

/-- Remark 16.8.3 (3): if `f` is irreducible and `g ≢ 0 (mod f)`, then
`gcd(g, f) ∣ 1`, the unit-tolerant form of `gcd(g, f) = 1`. -/
theorem gcd_dvd_one_of_irreducible {F : Type u} [Field F] [DecidableEq F] {f g : F[X]}
    (hg : ¬ PolynomialModEq f g 0) (hirr : Irreducible f) : EuclideanDomain.gcd g f ∣ 1 :=
  sorry

/-- Remark 16.8.3 (4): for a nontrivial factor `g` of `f` (`f = g * h` with both factors
non-units and proper: `g ≢ 0 (mod f)` and `h ≢ 0 (mod f)`), the class `[g]_f` is a zero
divisor of `E = F[X]/(f)`, annihilated by the non-zero class `[h]_f`. -/
theorem mk_isZeroDivisor_of_factor {F : Type u} [Field F] {f g h : F[X]} (hfac : f = g * h)
    (hg : ¬ IsUnit g) (hh : ¬ IsUnit h) (hgnz : ¬ f ∣ g) (hhnz : ¬ f ∣ h) :
    Ch7.IsZeroDivisor (Ideal.Quotient.mk (Ideal.span ({f} : Set F[X])) g) :=
  sorry

/-- Remark 16.8.3 (5): if `f ≠ 0` is a reducible non-unit, then `E = F[X]/(f)` is not an
integral domain. -/
theorem quotient_not_isDomain_of_reducible {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0)
    (hunit : ¬ IsUnit f) (hred : ¬ Irreducible f) :
    ¬ IsDomain (F[X] ⧸ Ideal.span ({f} : Set F[X])) :=
  sorry

/-- Remark 16.8.3 (6): if `f ≠ 0` is a reducible non-unit, then `E = F[X]/(f)` is not a
field. -/
theorem quotient_not_isField_of_reducible {F : Type u} [Field F] {f : F[X]} (hf : f ≠ 0)
    (hunit : ¬ IsUnit f) (hred : ¬ Irreducible f) :
    ¬ IsField (F[X] ⧸ Ideal.span ({f} : Set F[X])) :=
  sorry

end Ch16

/-! Canonical declarations reused by the statements above. -/

#check @PrincipalIdealRing.isMaximal_of_irreducible
#check @Ideal.Quotient.maximal_ideal_iff_isField_quotient
#check @Ideal.Quotient.eq_zero_iff_dvd
#check @Polynomial.degree_le_zero_iff
#check @Ch7.IsZeroDivisor

end
