/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Theorem_1_2_3

/-!
# Proposition 1.2.3: characterizations of the greatest common divisor

The source notes that `gcd(0, 0) = 0`. It further states that, when at least one of `a` and `b` is
nonzero, `gcd(a, b)` is the largest positive integer dividing both `a` and `b`, and also the
smallest positive integer expressible as `a * s + b * t` with `s, t : ℤ`.

The canonical value owner is `Int.gcd a b : ℕ`, and the predicate
`Int.IsGreatestCommonDivisor` records the largest-common-divisor characterization. The three
clauses are stated atomically below.
-/

public section

namespace Int

/-- Proposition 1.2.3 (1): with the convention for the greatest common divisor of integers,
`gcd(0, 0) = 0`. -/
theorem gcd_zero_zero : Int.gcd 0 0 = 0 :=
  sorry

/-- Proposition 1.2.3 (2): for all integers `a` and `b`, including `a = b = 0`, `Int.gcd a b`,
viewed in `ℤ`, is the non-negative greatest common divisor: it is non-negative, divides both `a`
and `b`, and every common divisor of `a` and `b` divides it. The source's "largest positive
integer" phrasing applies exactly when `a ≠ 0 ∨ b ≠ 0`, where positivity is supplied by
`gcd_pos_of_ne_zero`; the boundary case `a = b = 0` is `gcd_zero_zero`. -/
theorem isGreatestCommonDivisor_gcd (a b : ℤ) :
    Int.IsGreatestCommonDivisor (Int.gcd a b : ℤ) a b :=
  sorry

/-- Proposition 1.2.3 (2): when at least one of the integers `a` and `b` is nonzero, `Int.gcd a b`
is the positive integer dividing both `a` and `b` that every common divisor divides. Here "largest"
is meant in the divisibility order on positive integers. -/
theorem gcd_pos_of_ne_zero {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) : 0 < Int.gcd a b :=
  sorry

/-- Proposition 1.2.3 (2), companion: every pair of integers admits integer coefficients for
`Int.gcd a b`. This is the existence half of the linear-combination characterization in (3). -/
theorem exists_mul_add_mul_gcd (a b : ℤ) : ∃ s t : ℤ, a * s + b * t = (Int.gcd a b : ℤ) :=
  sorry

/-- Proposition 1.2.3 (3): when at least one of the integers `a` and `b` is nonzero, `Int.gcd a b`
is the smallest positive natural number expressible as `a * s + b * t` for integers `s` and `t`. -/
theorem isLeast_positive_combination_gcd {a b : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsLeast {n : ℕ | 0 < n ∧ ∃ s t : ℤ, a * s + b * t = (n : ℤ)} (Int.gcd a b) :=
  sorry

/-- When a or b is nonzero, the gcd is the greatest positive common divisor. -/
theorem gcd_isGreatest_positive_common_divisor {a b : ℤ} (h : a ≠ 0 ∨ b ≠ 0) :
    IsGreatest {d : ℤ | 0 < d ∧ d ∣ a ∧ d ∣ b} (Int.gcd a b : ℤ) := by sorry

end Int

/-! Canonical reductions for clause (2). The coefficient-existence bridge belongs to
Theorem 1.2.3 and is only a cross-reference here. -/

#check Int.gcd_zero_left
#check Int.gcd_least_linear
#check Int.gcd_pos_of_ne_zero_left
#check Int.isGreatestCommonDivisor_gcd_cast

-- Cross-reference (Theorem 1.2.3): `Int.gcd_dvd_iff_exists_eq_mul_add_mul`
