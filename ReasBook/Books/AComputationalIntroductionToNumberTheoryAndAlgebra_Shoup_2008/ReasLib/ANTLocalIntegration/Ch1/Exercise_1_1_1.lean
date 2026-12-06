/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Divisibility.Basic

public section

/-!
# Exercise 1.1.1: cancelling a nonzero factor in a divisibility test

The source asks: for integers `a, b, d` with `d ≠ 0`, show that `a ∣ b` if and only if
`d * a ∣ d * b`. Multiplication by the nonzero integer `d` is an order- and divisibility-reflecting
bijection of `ℤ`, so the test for `a ∣ b` is unchanged by passing to `d * a` and `d * b`.

The reusable content is a fact about divisibility on `ℤ`, so the labeled source-facing entry is a
thin theorem under the `Int` owner; the canonical cancellative form is owned by
`Int.mul_dvd_mul_iff_left`, whose printed naming does not literally present the source's
`d * a ∣ d * b` orientation, so the bridge is recorded rather than duplicated.
-/

namespace Int

/-- Exercise 1.1.1: for integers `a, b, d` with `d ≠ 0`, `a` divides `b` if and only if
`d * a` divides `d * b`. Multiplication by the nonzero factor `d` preserves and reflects the
divisibility relation on `ℤ`. -/
theorem dvd_mul_left_iff {a b d : ℤ} (hd : d ≠ 0) : a ∣ b ↔ d * a ∣ d * b :=
  sorry

/-- Exercise 1.1.1 (symmetric form): the same cancellative divisibility test as
`Int.dvd_mul_left_iff`, with the nonzero factor written on the right: for integers `a, b, d` with
`d ≠ 0`, `a` divides `b` if and only if `a * d` divides `b * d`. -/
theorem dvd_mul_right_iff {a b d : ℤ} (hd : d ≠ 0) : a ∣ b ↔ a * d ∣ b * d :=
  sorry

end Int

-- Canonical reuse anchors: the cancellative divisibility laws on `ℤ` under
-- `Int.dvd_mul_left_iff`. Their naming is not the source's, so they
-- are cited rather than aliased.
#check @Int.mul_dvd_mul_iff_left
#check @Int.mul_dvd_mul_iff_right

end
