/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Exercise 1.3.3: the product of gcd and lcm

For all integers `a` and `b`:

(a) `gcd(a, b) · lcm(a, b) = |a * b|`;
(b) if `gcd(a, b) = 1` then `lcm(a, b) = |a * b|`.

The canonical nonnegative values are the core natural-number-valued `Int.gcd` and `Int.lcm`; the
theorems below state the source identities both in their canonical `ℕ`-valued form and in the
source's `ℤ`-valued `|a * b|` form.
-/

namespace Int

public section

/-- The product identity, in canonical `ℕ`-valued form: for all integers `a` and `b`,
`Int.gcd a b * Int.lcm a b = a.natAbs * b.natAbs`. -/
theorem gcd_mul_lcm_natAbs (a b : ℤ) :
    Int.gcd a b * Int.lcm a b = a.natAbs * b.natAbs := sorry

/-- `Exercise 1.3.3 (1)`: for all integers `a` and `b`,
`gcd(a, b) · lcm(a, b) = |a * b|`, as an equality in `ℤ`. -/
theorem gcd_mul_lcm_abs (a b : ℤ) :
    (Int.gcd a b : ℤ) * (Int.lcm a b : ℤ) = Int.natAbs (a * b) := sorry

/-- The coprime case, in canonical `ℕ`-valued form: if `Int.gcd a b = 1`, then
`Int.lcm a b = a.natAbs * b.natAbs`. -/
theorem lcm_eq_natAbs_of_gcd_eq_one {a b : ℤ} (h : Int.gcd a b = 1) :
    Int.lcm a b = a.natAbs * b.natAbs := sorry

/-- `Exercise 1.3.3 (2)`: for all integers `a` and `b`, if `gcd(a, b) = 1` then
`lcm(a, b) = |a * b|`, as an equality in `ℤ`. -/
theorem lcm_cast_eq_abs_of_gcd_eq_one {a b : ℤ} (h : Int.gcd a b = 1) :
    (Int.lcm a b : ℤ) = Int.natAbs (a * b) := sorry

end

end Int
