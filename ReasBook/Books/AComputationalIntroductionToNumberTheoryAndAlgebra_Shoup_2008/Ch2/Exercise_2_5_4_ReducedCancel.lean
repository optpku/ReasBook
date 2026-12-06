/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.ZMod
public import Mathlib.Algebra.GroupWithZero.Basic

/-!
# Exercise 2.5.4: cancelling a squared factor in a reduced commutative ring

Reusable reduced-ring core behind the source exercise. If `n` is square-free then the residue ring
`ZMod n` is reduced — it has no nonzero nilpotent elements — and reducedness is exactly what makes a
common squared left factor cancellable: `x ^ 2 * y = x ^ 2 * z` forces `x * y = x * z`.

The primitive form is the zero-product statement `x ^ 2 * y = 0 → x * y = 0` over a commutative
monoid with zero, the weakest domain in which the argument `(x * y) ^ 2 = x * (x * y ^ 2) = 0`
makes sense; the cancellation form over a commutative ring follows by applying it to `y - z`. These
are the reusable owners; the labelled source-facing specialization
`ZMod.mul_eq_mul_of_squarefree_of_pow_two_mul_eq` lives in `Ch2/Exercise_2_5_4` and derives them
through mathlib's `isReduced_zmod` / `IsReduced` / `eq_zero_of_pow_eq_zero`.
-/

public section

namespace IsReduced

/-- Kernel form of squared-factor cancellation: in a reduced commutative monoid with zero, multiplication by `x`
and by `x ^ 2` have the same kernel of zero products, `x ^ 2 * y = 0 → x * y = 0`. The engine is
`(x * y) ^ 2 = x * (x * y ^ 2) = 0` together with reducedness `eq_zero_of_pow_eq_zero`. -/
theorem mul_eq_zero_of_pow_two_mul_eq_zero {R : Type u} [CommMonoidWithZero R] [IsReduced R]
    (x y : R) : x ^ 2 * y = 0 → x * y = 0 :=
  sorry

/-- Squared-factor cancellation in a reduced commutative ring: a common squared left factor
may be cancelled, `x ^ 2 * y = x ^ 2 * z → x * y = x * z`. This is the reusable core obtained from
`IsReduced.mul_eq_zero_of_pow_two_mul_eq_zero` applied to `y - z`. -/
theorem mul_eq_mul_of_pow_two_mul_eq {R : Type u} [CommRing R] [IsReduced R]
    (x y z : R) : x ^ 2 * y = x ^ 2 * z → x * y = x * z :=
  sorry

end IsReduced

end
