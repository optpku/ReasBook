/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Int.Defs
public import Mathlib.Algebra.GroupWithZero.Divisibility
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Algebra.Ring.Divisibility.Basic

public section

namespace Int

/-- Theorem 1.1.1 (i): every integer divides itself. -/
theorem dvd_self (a : ℤ) : a ∣ a :=
  dvd_refl a

/-- Theorem 1.1.1 (i): `1` divides every integer. -/
theorem one_dvd_int (a : ℤ) : (1 : ℤ) ∣ a :=
  one_dvd a

/-- Theorem 1.1.1 (i): every integer divides `0`. -/
theorem dvd_zero_int (a : ℤ) : a ∣ (0 : ℤ) :=
  dvd_zero a

/-- Theorem 1.1.1 (ii): `0` divides an integer `a` if and only if `a = 0`. -/
theorem zero_dvd_iff_eq_zero (a : ℤ) : (0 : ℤ) ∣ a ↔ a = 0 :=
  zero_dvd_iff

/-- Theorem 1.1.1 (iii): divisibility is unaffected by negating the divisor:
`a ∣ b` if and only if `-a ∣ b`. -/
theorem dvd_iff_neg_dvd (a b : ℤ) : a ∣ b ↔ -a ∣ b :=
  neg_dvd.symm

/-- Theorem 1.1.1 (iii): divisibility is unaffected by negating the dividend:
`-a ∣ b` if and only if `a ∣ -b`. -/
theorem neg_dvd_iff_dvd_neg (a b : ℤ) : -a ∣ b ↔ a ∣ -b :=
  neg_dvd.trans dvd_neg.symm

/-- Theorem 1.1.1 (iv): if `a` divides both `b` and `c`, then `a` divides `b + c`. -/
theorem dvd_add_of_dvd (a b c : ℤ) (hab : a ∣ b) (hac : a ∣ c) : a ∣ b + c :=
  dvd_add hab hac

/-- Theorem 1.1.1 (v): divisibility on `ℤ` is transitive: if `a ∣ b` and `b ∣ c`,
then `a ∣ c`. -/
theorem dvd_of_dvd_of_dvd (a b c : ℤ) (hab : a ∣ b) (hbc : b ∣ c) : a ∣ c :=
  dvd_trans hab hbc

end Int

namespace Int

/-- Theorem 1.1.2 (1): if a nonzero integer `b` is divisible by `a`, then
`1 ≤ |a|`, i.e. `1 ≤ a.natAbs`. -/
theorem one_le_natAbs_of_dvd (a b : ℤ) (hab : a ∣ b) (hb : b ≠ 0) : 1 ≤ a.natAbs :=
  Int.natAbs_pos.mpr (ne_zero_of_dvd_ne_zero hb hab)

/-- Theorem 1.1.2 (2): if a nonzero integer `b` is divisible by `a`, then
`|a| ≤ |b|`, i.e. `a.natAbs ≤ b.natAbs`. -/
theorem natAbs_le_of_dvd (a b : ℤ) (hab : a ∣ b) (hb : b ≠ 0) : a.natAbs ≤ b.natAbs :=
  Int.natAbs_le_of_dvd_ne_zero hab hb

end Int

/-- Theorem 1.1.3 (1): for integers `a` and `b`, mutual divisibility `a ∣ b` and `b ∣ a` holds
if and only if `a = b` or `a = -b`. -/
theorem Int.dvd_antisymm_iff_eq_or_eq_neg {a b : ℤ} : a ∣ b ∧ b ∣ a ↔ a = b ∨ a = -b := by rw [dvd_dvd_iff_associated, Int.associated_iff_natAbs, Int.natAbs_eq_natAbs_iff]

/-- Theorem 1.1.3 (2): for every integer `a`, `a ∣ 1` holds if and only if `a = 1` or
`a = -1`. -/
theorem Int.dvd_one_iff_eq_or_eq_neg_one {a : ℤ} : a ∣ 1 ↔ a = 1 ∨ a = -1 := by rw [← isUnit_iff_dvd_one, Int.isUnit_iff]

end
