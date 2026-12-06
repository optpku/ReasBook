/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.RingTheory.Int.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_2

/-!
# Definition 1.2.4: common divisors and greatest common divisors of integers

The source (Section 1.2, "Ideals and greatest common divisors") defines, for `a, b : ℤ`:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF pp. 24, 470.



The two notions are introduced here as the predicates `Int.IsCommonDivisor` and
`Int.IsGreatestCommonDivisor`, together with their unfolding `_iff` companions and the source's
immediate consequences. The canonical value-level owner of the greatest common divisor is the
non-negative natural number `Int.gcd a b`, and the companion `Int.isGreatestCommonDivisor_iff_gcd`
identifies the source's characteristic predicate with it; in particular
`Int.isGreatestCommonDivisor_gcd_cast` records that `Int.gcd a b` is *a* greatest common divisor
and `Int.isGreatestCommonDivisor_unique` records its uniqueness, matching Theorem 1.7 of the
source. The neighbouring item Definition 1.2.5 builds `gcd(a, b)` and "relatively prime" on top of
`Int.gcd`, so no new bundled owner is introduced.
-/

public section

namespace Int

/-- Definition 1.2.4: `d` is a common divisor of `a` and `b` when `d ∣ a` and `d ∣ b`. This is the
first notion defined by the source. -/
def IsCommonDivisor (d a b : ℤ) : Prop :=
  d ∣ a ∧ d ∣ b

/-- Unfolding specification of `Int.IsCommonDivisor`: `d` is a common divisor of `a` and `b`
exactly when `d ∣ a` and `d ∣ b`. -/
theorem isCommonDivisor_iff (d a b : ℤ) : IsCommonDivisor d a b ↔ d ∣ a ∧ d ∣ b :=
  sorry

/-- Definition 1.2.4: `d` is a greatest common divisor of `a` and `b` when `d` is non-negative,
`d` is a common divisor of `a` and `b`, and every common divisor of `a` and `b` divides `d`. This
is the source's defining characterization of a greatest common divisor. -/
def IsGreatestCommonDivisor (d a b : ℤ) : Prop :=
  0 ≤ d ∧ IsCommonDivisor d a b ∧ ∀ e : ℤ, IsCommonDivisor e a b → e ∣ d

/-- Unfolding specification of `Int.IsGreatestCommonDivisor`: `d` is a greatest common divisor of
`a` and `b` exactly when `d` is non-negative, `d ∣ a` and `d ∣ b`, and every common divisor `e` of
`a` and `b` divides `d`. This is the source's definition with both clauses spelled out. -/
theorem isGreatestCommonDivisor_iff (d a b : ℤ) :
    IsGreatestCommonDivisor d a b ↔
      0 ≤ d ∧ d ∣ a ∧ d ∣ b ∧ ∀ e : ℤ, e ∣ a → e ∣ b → e ∣ d :=
  sorry

/-- Clause projection of `Int.IsCommonDivisor`: a common divisor of `a` and `b` divides `a`. -/
theorem IsCommonDivisor.dvd_left {d a b : ℤ} (h : IsCommonDivisor d a b) : d ∣ a :=
  sorry

/-- Clause projection of `Int.IsCommonDivisor`: a common divisor of `a` and `b` divides `b`. -/
theorem IsCommonDivisor.dvd_right {d a b : ℤ} (h : IsCommonDivisor d a b) : d ∣ b :=
  sorry

/-- Clause projection of `Int.IsGreatestCommonDivisor`: a greatest common divisor of `a` and `b`
is non-negative. -/
theorem IsGreatestCommonDivisor.nonneg {d a b : ℤ} (h : IsGreatestCommonDivisor d a b) : 0 ≤ d :=
  sorry

/-- Clause projection of `Int.IsGreatestCommonDivisor`: a greatest common divisor of `a` and `b`
is a common divisor of `a` and `b`. -/
theorem IsGreatestCommonDivisor.isCommonDivisor {d a b : ℤ}
    (h : IsGreatestCommonDivisor d a b) : IsCommonDivisor d a b :=
  sorry

/-- The maximality clause of `Int.IsGreatestCommonDivisor`: every common divisor `e` of `a` and
`b` divides a greatest common divisor `d` of `a` and `b`. -/
theorem IsGreatestCommonDivisor.dvd_of_isCommonDivisor {d a b : ℤ}
    (h : IsGreatestCommonDivisor d a b) {e : ℤ} (he : IsCommonDivisor e a b) : e ∣ d :=
  sorry

/-- A greatest common divisor of `a` and `b` divides `a`. -/
theorem IsGreatestCommonDivisor.dvd_left {d a b : ℤ} (h : IsGreatestCommonDivisor d a b) :
    d ∣ a :=
  sorry

/-- A greatest common divisor of `a` and `b` divides `b`. -/
theorem IsGreatestCommonDivisor.dvd_right {d a b : ℤ} (h : IsGreatestCommonDivisor d a b) :
    d ∣ b :=
  sorry

/-- The source's "non-negative" clause combined with the divisibility clauses: `Int.gcd a b`,
viewed in `ℤ`, is a greatest common divisor of `a` and `b`. This records that `gcd(a, b)`
satisfies the source's defining characterization, matching the existence half of Theorem 1.7.
It holds for all `a, b`, including `a = b = 0` where `Int.gcd 0 0 = 0`. -/
theorem isGreatestCommonDivisor_gcd_cast (a b : ℤ) :
    IsGreatestCommonDivisor (Int.gcd a b : ℤ) a b :=
  sorry

/-- Bridge to the canonical value owner: `d` is a greatest common divisor of `a` and `b` exactly
when `d = Int.gcd a b`. Since `Int.gcd a b` is the non-negative canonical choice, this identifies
the source's `Prop`-valued notion with that canonical value. -/
theorem isGreatestCommonDivisor_iff_gcd {d a b : ℤ} :
    IsGreatestCommonDivisor d a b ↔ d = (Int.gcd a b : ℤ) :=
  sorry

/-- Uniqueness of greatest common divisors (the uniqueness half of Theorem 1.7): if `d` and `e`
are both greatest common divisors of `a` and `b`, then `d = e`. -/
theorem isGreatestCommonDivisor_unique {d e a b : ℤ}
    (hd : IsGreatestCommonDivisor d a b) (he : IsGreatestCommonDivisor e a b) : d = e :=
  sorry

/-- The source's normalized witness `gcd(a, b)`: `Int.gcd a b` satisfies the defining
characterization of a greatest common divisor. This is a restatement of
`Int.isGreatestCommonDivisor_gcd_cast`, valid for all `a` and `b`. -/
theorem gcd_isGreatestCommonDivisor (a b : ℤ) :
    IsGreatestCommonDivisor (Int.gcd a b : ℤ) a b :=
  sorry

/-- The case `a = b = 0` of the source's existence statement: the only greatest common divisor of
`0` and `0` is `Int.gcd 0 0 = 0`, so the existence half of Theorem 1.7 holds here as well and no
non-vanishing side condition is needed. -/
theorem isGreatestCommonDivisor_zero : IsGreatestCommonDivisor 0 (0 : ℤ) (0 : ℤ) :=
  sorry

end Int

-- Canonical mathlib API underlying Definition 1.2.4: the value owner `Int.gcd` with its
-- divisibility/non-negativity lemmas, the saturated greatest-element characterization of a gcd,
-- and the surrounding gcd-monoid lattice used throughout the chapter.
#check Int.gcd
#check Int.gcd_dvd_left
#check Int.gcd_dvd_right
#check Int.dvd_gcd
#check Int.gcd_nonneg
#check Int.natAbs_gcd
#check Int.gcd_pos_of_ne_zero_left
#check Int.gcd_zero_left
#check Int.gcd_zero_right
#check Int.isCoprime_iff_gcd_eq_one

namespace Int

-- The source's "there exists a unique greatest common divisor" restated at the canonical owner:
-- `Int.gcd a b` is always a greatest common divisor of `a` and `b`. `Int.gcd a b = 0` exactly
-- when `a = b = 0`, so the side condition `a ≠ 0 ∨ b ≠ 0` is not needed for the existence half
-- of Theorem 1.7; it only records when the normalized value `Int.gcd a b` is non-zero.
#check Int.isGreatestCommonDivisor_gcd_cast
#check Int.isGreatestCommonDivisor_iff_gcd
#check Int.isGreatestCommonDivisor_unique
#check Int.gcd_isGreatestCommonDivisor
#check Int.isGreatestCommonDivisor_zero

end Int

end
