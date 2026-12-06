/-
Authors: Yankun Wang
-/

module

import Init
public import Mathlib.Data.Int.GCD
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic

-- Declarations for this item will be appended below by the statement pipeline.

/-!
# Least common multiples of integers

The canonical nonnegative value of the least common multiple is core `Int.lcm`, whose result is a
natural number coerced into `ℤ`. This file records the source's universal-property definition as
the proof-only predicate `Int.IsLeastCommonMultiple`, relates it to `Int.lcm`, and states the zero,
prime-valuation, and smallest-positive characterizations from Definition 1.3.2.
-/

namespace Int

public section

/-- An integer `m` is a common multiple of `a` and `b` when both `a` and `b` divide `m`. -/
def IsCommonMultiple (a b m : ℤ) : Prop :=
  a ∣ m ∧ b ∣ m

/-- Definition 1.3.2: the least common multiple of `a` and `b` is a nonnegative common multiple
which divides every common multiple of `a` and `b`. -/
def IsLeastCommonMultiple (a b m : ℤ) : Prop :=
  0 ≤ m ∧ IsCommonMultiple a b m ∧ ∀ k : ℤ, IsCommonMultiple a b k → m ∣ k

/-- Unfolding specification of `Int.IsLeastCommonMultiple`: `m` is the least common multiple of
`a` and `b` exactly when `m` is nonnegative, both `a` and `b` divide `m`, and every common multiple
of `a` and `b` is divisible by `m`. -/
theorem isLeastCommonMultiple_iff (a b m : ℤ) :
    IsLeastCommonMultiple a b m ↔
      0 ≤ m ∧ IsCommonMultiple a b m ∧ ∀ k : ℤ, IsCommonMultiple a b k → m ∣ k := sorry

/-- Unfolding specification of `Int.IsCommonMultiple`. -/
theorem isCommonMultiple_iff (a b m : ℤ) : IsCommonMultiple a b m ↔ a ∣ m ∧ b ∣ m := sorry

/-- A least common multiple is nonnegative. -/
theorem IsLeastCommonMultiple.nonneg {a b m : ℤ} (h : IsLeastCommonMultiple a b m) : 0 ≤ m := sorry

/-- A least common multiple is a common multiple. -/
theorem IsLeastCommonMultiple.isCommonMultiple {a b m : ℤ}
    (h : IsLeastCommonMultiple a b m) : IsCommonMultiple a b m := sorry

/-- The first integer divides every least common multiple of it and a second integer. -/
theorem IsLeastCommonMultiple.left_dvd {a b m : ℤ}
    (h : IsLeastCommonMultiple a b m) : a ∣ m := sorry

/-- The second integer divides every least common multiple of it and a first integer. -/
theorem IsLeastCommonMultiple.right_dvd {a b m : ℤ}
    (h : IsLeastCommonMultiple a b m) : b ∣ m := sorry

/-- Divisibility universal property: every common multiple of `a` and `b` is divisible by their
least common multiple. -/
theorem IsLeastCommonMultiple.dvd_of_isCommonMultiple {a b m : ℤ}
    (h : IsLeastCommonMultiple a b m) {k : ℤ} (hk : IsCommonMultiple a b k) : m ∣ k := sorry

/-- The core value `Int.lcm a b`, coerced to `ℤ`, satisfies the source definition of the least
common multiple. -/
theorem isLeastCommonMultiple_lcm (a b : ℤ) : IsLeastCommonMultiple a b (lcm a b : ℤ) := sorry

/-- The least common multiple exists for every pair of integers. -/
theorem exists_isLeastCommonMultiple (a b : ℤ) : ∃ m : ℤ, IsLeastCommonMultiple a b m := sorry

/-- Uniqueness of the least common multiple: for a nonnegative integer `m`, it is the least common
multiple of `a` and `b` exactly when it equals the canonical value `Int.lcm a b`. -/
theorem isLeastCommonMultiple_iff_eq_lcm (a b : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    IsLeastCommonMultiple a b m ↔ m = (lcm a b : ℤ) := sorry

/-- Rewrite-facing form of uniqueness: the canonical `Int.lcm a b` is the unique nonnegative least
common multiple of `a` and `b`. -/
theorem lcm_eq_iff_isLeastCommonMultiple (a b : ℤ) {m : ℤ} (hm : 0 ≤ m) :
    (lcm a b : ℤ) = m ↔ IsLeastCommonMultiple a b m := sorry

/-- Definition 1.3.2: if either integer is zero then the least common multiple is zero. -/
theorem isLeastCommonMultiple_eq_zero_of_eq_zero_left {a b : ℤ} (ha : a = 0) :
    IsLeastCommonMultiple a b 0 := sorry

/-- Definition 1.3.2: if either integer is zero then the least common multiple is zero. -/
theorem isLeastCommonMultiple_eq_zero_of_eq_zero_right {a b : ℤ} (hb : b = 0) :
    IsLeastCommonMultiple a b 0 := sorry

/-- Definition 1.3.2: the canonical least common multiple is zero exactly when one of the
arguments is zero. -/
theorem lcm_eq_zero_iff_lcm (a b : ℤ) : (lcm a b : ℤ) = 0 ↔ a = 0 ∨ b = 0 := sorry

/-- Definition 1.3.2: when both arguments are nonzero, the `p`-adic valuation of the least common
multiple is the maximum of the `p`-adic valuations of the arguments. -/
theorem padicValInt_lcm {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p ((lcm a b : ℕ) : ℤ) = max (padicValInt p a) (padicValInt p b) := sorry

/-- Definition 1.3.2, prime-by-prime form (nonzero-argument branch, forward direction): any integer
`m` equal to the least common multiple of `a` and `b` has, for every prime `p`, `p`-adic valuation
the maximum of the `p`-adic valuations of `a` and `b`. -/
theorem padicValInt_eq_max_of_eq_lcm {a b m : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hm : m = (lcm a b : ℤ)) :
    ∀ p : ℕ, p.Prime → padicValInt p m = max (padicValInt p a) (padicValInt p b) := sorry

/-- Definition 1.3.2, prime-by-prime form (nonzero-argument branch, converse): a positive integer
`m` bounded above by the least common multiple of `a` and `b` equals that least common multiple when
for every prime `p` its `p`-adic valuation is the maximum of the `p`-adic valuations of `a` and `b`.
The explicit upper bound is redundant for a positive candidate. -/
theorem eq_lcm_of_forall_padicValInt_eq_max {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    {m : ℤ} (hm : 0 < m) (hle : m ≤ (lcm a b : ℤ))
    (hval : ∀ p : ℕ, p.Prime → padicValInt p m = max (padicValInt p a) (padicValInt p b)) :
    m = (lcm a b : ℤ) := sorry

/-- Definition 1.3.2, smallest-positive form (nonzero-argument branch): if neither `a` nor `b` is
zero, then the least common multiple is at most every positive common multiple. -/
theorem lcm_le_of_pos_of_isCommonMultiple {a b k : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hk : 0 < k)
    (h : IsCommonMultiple a b k) : (lcm a b : ℤ) ≤ k := sorry

/-- Nonzero form of Definition 1.3.2's smallest-positive characterization: the canonical least
common multiple is the least positive common multiple of `a` and `b`. -/
theorem lcm_isLeast_of_pos_of_isCommonMultiple {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < (lcm a b : ℤ) ∧ IsCommonMultiple a b (lcm a b : ℤ) ∧
      ∀ k : ℤ, 0 < k → IsCommonMultiple a b k → (lcm a b : ℤ) ≤ k := sorry

end

/-- The finite prime-power product representing the lcm of nonzero a and b. -/
public theorem lcm_eq_prod_padicValInt_max {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Int.lcm a b = ∏ p ∈ (a.natAbs.factorization ⊔ b.natAbs.factorization).support,
      p ^ max (padicValInt p a) (padicValInt p b) := by sorry

end Int
