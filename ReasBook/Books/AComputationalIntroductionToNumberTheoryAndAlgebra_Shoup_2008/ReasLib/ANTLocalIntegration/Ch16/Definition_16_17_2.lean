/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Algebra.GCDMonoid.Basic

/-!
# Definition 16.17.2: common divisors, greatest common divisors, and relatively prime elements

Source (Shoup, Definition 16.17.2). Throughout, `D` denotes an integral domain. For `a, b ∈ D`:

* `d ∈ D` is a **common divisor** of `a` and `b` if `d ∣ a` and `d ∣ b`;
* such a `d` is a **greatest common divisor** of `a` and `b` if all other common divisors of `a`
  and `b` divide `d`;
* `a` and `b` are **relatively prime** if the only common divisors of `a` and `b` are units.

The source adds that a greatest common divisor is unique up to multiplication by units whenever it
exists, that gcds need not exist in a general integral domain (unlike `ℤ` and `F[X]`), and that gcds
are deliberately not normalized.

Translation. The divisibility relation `d ∣ a` and the unit predicate `IsUnit` are reused from
mathlib; "unique up to multiplication by units" is `Associated`. The three defining clauses are
formalized as the predicates `Ch16.IsCommonDivisor` and `Ch16.IsGCD` over an ambient
`[CommMonoidWithZero α]` — the weakest level on which `∣`, `IsUnit`, and `Associated` are defined —
with the source's domain setting recovered by the uniqueness corollary
`Ch16.IsGCD.associated_of_isDomain` under `[CommRing D] [IsDomain D]`. This generic layer is the
direct-import contract of `Ch16.Definition_16_17_3`, which reuses both relations verbatim. The
relatively-prime clause reuses mathlib's `IsRelPrime` verbatim (its docstring is literally "every
common divisor is a unit"). Existence of a gcd is *not* assumed: `Ch16.IsGCD a b d` is a relation
that is meaningful even when no gcd exists, and the bridge to the canonical operation `gcd` is only
stated under `[NormalizedGCDMonoid α]`, which supplies existence and normalization. No
normalization or distinguished representative is introduced for the general relation.
-/

public section

namespace Ch16

variable {α : Type u} [CommMonoidWithZero α]

/-- **Definition 16.17.2 (1)** (common divisors): `d` is a **common divisor** of `a` and `b` when
`d ∣ a` and `d ∣ b` (Shoup, Definition 16.17.2). -/
def IsCommonDivisor (a b d : α) : Prop :=
  d ∣ a ∧ d ∣ b

/-- **Definition 16.17.2 (2)** (greatest common divisors): `d` is a **greatest common divisor** of
`a` and `b` when `d` is a common divisor of `a` and `b` and every common divisor of `a` and `b`
divides `d`. This is a relation that does not presuppose existence: in a general integral domain
gcds need not exist, and no gcd is normalized, so one speaks only of "a" greatest common divisor. -/
def IsGCD (a b d : α) : Prop :=
  IsCommonDivisor a b d ∧ ∀ e : α, IsCommonDivisor a b e → e ∣ d

/-- Characterization of `IsCommonDivisor`: `d` is a common divisor of `a` and `b` exactly when
`d ∣ a` and `d ∣ b`. -/
theorem isCommonDivisor_iff (a b d : α) :
    IsCommonDivisor a b d ↔ d ∣ a ∧ d ∣ b :=
  sorry

/-- Characterization of `IsGCD`: `d` is a greatest common divisor of `a` and `b` exactly when
`d ∣ a`, `d ∣ b`, and every common divisor of `a` and `b` divides `d`. -/
theorem isGCD_iff (a b d : α) :
    IsGCD a b d ↔ d ∣ a ∧ d ∣ b ∧ ∀ e : α, e ∣ a → e ∣ b → e ∣ d :=
  sorry

/-- A greatest common divisor of `a` and `b` divides `a`. -/
theorem IsGCD.dvd_left {a b d : α} (h : IsGCD a b d) : d ∣ a :=
  sorry

/-- A greatest common divisor of `a` and `b` divides `b`. -/
theorem IsGCD.dvd_right {a b d : α} (h : IsGCD a b d) : d ∣ b :=
  sorry

/-- A greatest common divisor of `a` and `b` is divided by every common divisor of `a` and `b`. -/
theorem IsGCD.dvd_of_commonDivisor {a b d e : α} (h : IsGCD a b d)
    (he : IsCommonDivisor a b e) : e ∣ d :=
  sorry

/-- The source phrase "all other common divisors of `a` and `b` divide `d`": if `d` is a greatest
common divisor of `a` and `b`, then every `e` dividing both `a` and `b` divides `d`. This
projection takes the divisibility hypotheses of a common divisor directly, without requiring the
caller to package them as `IsCommonDivisor`. -/
theorem IsGCD.dvd_of_isCommonDivisor {a b d e : α} (h : IsGCD a b d)
    (hda : d ∣ a) (hdb : d ∣ b) (hed : e ∣ a) (heb : e ∣ b) : e ∣ d :=
  sorry

/-- A greatest common divisor of `a` and `b` is a common divisor of `a` and `b`. -/
theorem IsGCD.isCommonDivisor {a b d : α} (h : IsGCD a b d) : IsCommonDivisor a b d :=
  sorry

/-- If `a` and `b` are relatively prime, every common divisor of `a` and `b` is a unit
(Shoup, Definition 16.17.2). -/
theorem IsCommonDivisor.isUnit_of_isRelPrime {a b d : α} (h : IsCommonDivisor a b d)
    (hab : IsRelPrime a b) : IsUnit d :=
  sorry

/-- Relatively prime elements of `D` are exactly those whose common divisors are all units. This
restates the source's relativized third clause through `IsCommonDivisor`, matching mathlib's
`IsRelPrime`. -/
theorem isRelPrime_iff_no_common_divisor (a b : α) :
    IsRelPrime a b ↔ ∀ d : α, IsCommonDivisor a b d → IsUnit d :=
  sorry

variable {M : Type u} [CommMonoidWithZero M]

/-- Unique up to multiplication by units: if `d` and `d'` are both greatest common divisors of
`a` and `b`, then `Associated d d'`. This is the source's sentence "a greatest common divisor is
unique, up to multiplication by units, if it exists at all". The hypothesis `IsLeftCancelMulZero`
is automatic for an integral domain. -/
theorem IsGCD.associated [IsLeftCancelMulZero M] {a b d d' : M} (h : IsGCD a b d)
    (h' : IsGCD a b d') : Associated d d' :=
  sorry

variable {D : Type u} [CommRing D] [IsDomain D]

/-- The source's uniqueness clause "unique, up to multiplication by units, if it exists at all"
specialized to the integral domain `D` in which Shoup works. -/
theorem IsGCD.associated_of_isDomain {a b d d' : D} (h : IsGCD a b d) (h' : IsGCD a b d') :
    Associated d d' :=
  sorry

variable {N : Type u} [CommMonoidWithZero N]

/-- Under `[NormalizedGCDMonoid N]` the canonical operation `gcd a b` is a greatest common divisor
of `a` and `b`. This is a bridge to the canonical gcd; the source's `IsGCD` does not presuppose
such an operation, which need not exist in a general integral domain, and no general gcd is
normalized. -/
theorem isGCD_gcd [NormalizedGCDMonoid N] (a b : N) : IsGCD a b (gcd a b) :=
  sorry

/-- Under `[NormalizedGCDMonoid N]`, `d` is a greatest common divisor of `a` and `b` exactly when
`d` is associated to `gcd a b`. This is the source's "unique up to multiplication by units"
combined with the canonical operation `GCDMonoid.gcd`. -/
theorem isGCD_iff_associated_gcd [NormalizedGCDMonoid N] (a b d : N) :
    IsGCD a b d ↔ Associated d (gcd a b) :=
  sorry

end Ch16

end

open Ch16

-- Canonical owners reused directly (no new declaration): the source's relativized
-- relatively-prime clause, the "up to multiplication by units" relation, and the canonical gcd
-- operation with its greatest-divisor and existence characterizations.
#check IsRelPrime
#check Associated
#check GCDMonoid.gcd
#check gcd_dvd_left
#check gcd_dvd_right
#check gcd_greatest_associated
#check isGCDMonoid_iff_exists_gcd
#check dvd_gcd_iff
#check dvd_gcd
#check associated_of_dvd_dvd
#check dvd_dvd_iff_associated
#check IsRelPrime.symm
#check isRelPrime_self
