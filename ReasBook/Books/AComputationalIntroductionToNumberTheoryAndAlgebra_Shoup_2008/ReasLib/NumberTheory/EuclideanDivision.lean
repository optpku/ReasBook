/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Lemmas
public import Mathlib.Order.Interval.Set.Basic

/-!
# Euclidean division on the integers

For a positive divisor `b`, the Euclidean remainder `a % b` of an integer `a` is reached from
`a` by repeatedly subtracting `b` while the current value is at least `b`, or adding `b` while it
is negative. The value reached is `a - b * (a / b)`, the Euclidean quotient being `a / b`; a
negative quotient corresponds to the corresponding number of additions of `b`. The remainder
always lies in the half-open interval `[0, b)`.
-/

@[expose] public section

namespace Int

/-- For integers `a` and `b` with `0 < b`, the Euclidean remainder `a % b` equals
`a - b * (a / b)`, the value reached after subtracting `b` (or adding `b` when `a` is negative)
until the result lies in `[0, b)`. -/
theorem emod_eq_sub_mul_ediv (a b : ℤ) (hb : 0 < b) : a % b = a - b * (a / b) := sorry

/-- For integers `a` and `b` with `0 < b`, the Euclidean remainder `a % b` lies in the
half-open interval `[0, b)`. -/
theorem emod_mem_Ico (a b : ℤ) (hb : 0 < b) : a % b ∈ Set.Ico 0 b := sorry

/-- For integers `a` and a nonzero integer `b`, the Euclidean remainder satisfies
`a % b = a - b * (a / b)`, with `a / b` the Euclidean quotient. -/
theorem emod_sub_mul_ediv_of_ne_zero (a b : ℤ) (hb : b ≠ 0) :
    a % b = a - b * (a / b) := sorry

end Int
