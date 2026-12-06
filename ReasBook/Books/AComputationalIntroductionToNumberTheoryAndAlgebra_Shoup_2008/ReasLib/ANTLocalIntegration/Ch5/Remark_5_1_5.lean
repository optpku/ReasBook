/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.Chebyshev

/-!
# Remark 5.1.5

The bound of Theorem 5.1.4 (`Chebyshev.theta_lt_two_log_two_mul`) can be restated
exponentially: for `x ≥ 1`, the product of the primes `p ≤ x` is less than `4 ^ x`.

Under the chapter's convention that `∏_{p ≤ x} p` runs over the primes `p ≤ x`,
this product is `primorial ⌊x⌋₊`, the product of the primes `≤ ⌊x⌋`
(`primorial_eq_prod_primesLE`), so the statement is the real-exponent inequality
`primorial ⌊x⌋₊ < 4 ^ x` under the same side condition `1 ≤ x` as Theorem 5.1.4.
-/

/-- **Remark 5.1.5**. Another way of stating Theorem 5.1.4 is
`∏_{p ≤ x} p < 4 ^ x` for `x ≥ 1`, where the product runs over the primes
`p ≤ x`; this is `primorial ⌊x⌋₊ < 4 ^ x` as a real inequality. -/
public theorem primorial_floor_lt_four_pow (x : ℝ) (hx : 1 ≤ x) :
    (primorial ⌊x⌋₊ : ℝ) < (4 : ℝ) ^ x := sorry

-- Canonical nat-indexed and logarithmic forms of the prime-product bound.
#check primorial_le_four_pow
#check primorial_lt_four_pow
#check primorial_eq_prod_primesLE
#check Chebyshev.theta_eq_log_primorial
#check Chebyshev.theta_le_log4_mul_x
