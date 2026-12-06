/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2

/-!
# Definition 16.17.4: common divisors, greatest common divisors, and relatively prime elements

Source (Shoup, Definition 16.17.4). For an integral domain `D` and `a, b ∈ D`, a common divisor of
`a` and `b` is an element dividing both; a greatest common divisor is a common divisor that is
divided by every other common divisor; and `a` and `b` are relatively prime when every common
divisor is a unit. A greatest common divisor, when it exists, is unique up to multiplication by
units; in a general integral domain gcds need not exist and are not normalized.

All of these notions are already formalized in `Ch16.Definition_16_17_2`: `Ch16.IsCommonDivisor`
and `Ch16.IsGCD` are the source relations (without an existence assumption), `IsRelPrime` is
mathlib's relativized relatively-prime predicate, `Associated` expresses uniqueness up to units,
and `Ch16.IsRelPrime_iff_no_common_divisor` bridges relative primality to the common-divisor
characterization. This item therefore introduces no new declaration.
-/

public section

open Ch16

/-!
## Definition 16.17.4

Canonical owners and their specifications, reused directly:

* common divisors and greatest common divisors are the relations `IsCommonDivisor` and `IsGCD`,
  defined for arbitrary elements with no existence or normalization assumption;
* relative primality is mathlib's `IsRelPrime`, and `isRelPrime_iff_no_common_divisor` records the
  source's "only common divisors are units" wording;
* uniqueness up to multiplication by units is `IsGCD.associated_of_isDomain` in an integral domain.

The general relations live over `[CommMonoidWithZero α]`; the source's integral-domain setting is
the explicit `[CommRing D] [IsDomain D]` context of the uniqueness declaration below.
-/
#check @IsCommonDivisor
#check @IsGCD
#check @isCommonDivisor_iff
#check @isGCD_iff
#check @IsRelPrime
#check @isRelPrime_iff_no_common_divisor
#check @IsGCD.associated_of_isDomain

/-! In the integral domain `D` of the source, uniqueness up to units has the stated assumptions. -/
example {D : Type u} [CommRing D] [IsDomain D] {a b d d' : D}
    (h : IsGCD a b d) (h' : IsGCD a b d') : Associated d d' :=
  IsGCD.associated_of_isDomain h h'

end
