/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Localization.Rat
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Exercise 1.3.8

Let `n` and `k` be positive integers and let `x : ℚ` satisfy `x ^ k = n`. Then `x` is an integer,
i.e. `∃ m : ℤ, (m : ℚ) = x`. In other words, the `k`-th root of `n` is either an integer or is
irrational.

The book prints this exercise as Exercise 1.26. The statement is the concrete `ℚ`/`ℤ`
specialization of the integral root theorem: `x ^ k = n` says `x` is a root of the monic polynomial
`X ^ k - n`, and `ℤ` is integrally closed in its fraction field `ℚ`.
-/

public section

namespace Rat

/-- Exercise 1.3.8: if `n` and `k` are positive integers and `x : ℚ` satisfies `x ^ k = n`, then
`x` is an integer, i.e. `∃ m : ℤ, (m : ℚ) = x`; equivalently the `k`-th root of `n` is an integer
or irrational. -/
theorem int_of_pow_eq_natCast {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {x : ℚ}
    (hx : x ^ k = (n : ℚ)) : ∃ m : ℤ, (m : ℚ) = x := sorry

end Rat

/-- The book's `in other words` reformulation of Exercise 1.3.8 over the reals: if `n` and `k` are
positive integers and `x : ℝ` satisfies `x ^ k = n`, then `x` is an integer or is irrational. -/
theorem int_or_irrational_of_pow_eq_natCast {n k : ℕ} (hn : 0 < n) (hk : 0 < k) {x : ℝ}
    (hx : x ^ k = (n : ℝ)) : (∃ m : ℤ, (m : ℝ) = x) ∨ Irrational x := sorry

end

-- Canonical mathlib facts underlying the statement: the integral root theorem for a rational root
-- of a monic polynomial, the integrally-closed fraction-field form, the `ℚ`-integer predicate
-- bridge, and the real irrationality form for non-integer `k`-th roots.
#check IsIntegrallyClosed.isIntegral_iff
#check isInteger_of_is_root_of_monic
#check Rat.isLocalizationIsInteger_iff
#check irrational_nrt_of_notint_nrt
