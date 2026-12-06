/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.SumTwoSquares
public import Mathlib.Data.Int.NatAbs

/-!
# Uniqueness of a prime's sum-of-two-squares representation

An odd prime `p` written as a sum of two integer squares has exactly one representation up to
independently changing the signs of the two coordinates and swapping the two coordinates.

Reading `x ^ 2 + y ^ 2 = p` as the squared norm of the integer pair `(x, y)`, the classification
`(x, y) ∈ {(±r, ±t), (±t, ±r)}` over `ℤ` is recorded by `Int.sq_add_sq_prime_unique`.
Primality is carried by the canonical instance `[Fact p.Prime]`, and oddness is an explicit
hypothesis.
-/

public section

namespace Int

/-- If `p` is an odd prime and both `(r, t)` and `(x, y)` are integer solutions of
`u ^ 2 + v ^ 2 = p`, then `(x, y)` is `(±r, ±t)` or `(±t, ±r)`, i.e.
`(x = r ∨ x = -r) ∧ (y = t ∨ y = -t)`, or `(x = t ∨ x = -t) ∧ (y = r ∨ y = -r)`. -/
theorem sq_add_sq_prime_unique {p : ℕ} [Fact p.Prime] (hp : Odd p) {r t : ℤ}
    (hr : r ^ 2 + t ^ 2 = (p : ℤ)) {x y : ℤ} (hx : x ^ 2 + y ^ 2 = (p : ℤ)) :
    ((x = r ∨ x = -r) ∧ (y = t ∨ y = -t)) ∨ ((x = t ∨ x = -t) ∧ (y = r ∨ y = -r)) :=
  sorry

end Int

end
