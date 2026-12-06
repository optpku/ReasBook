/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Floor and division by positive integers

For a real number `x` and a positive integer `n`, the integer part of `x / n` agrees with the
integer quotient of `⌊x⌋` by `n`: both equal `⌊x⌋ / n` as integers. Equivalently, in real terms,
`⌊⌊x⌋ / n⌋ = ⌊x / n⌋`.

For positive integers `a`, `b`, and `c` this gives the iterated floor identity
`⌊⌊a / b⌋ / c⌋ = ⌊a / (b * c)⌋`, since the inner floor of `a / b` may be taken before dividing
by `c`.
-/

@[expose] public section

namespace Int

/-- For a real number `x` and a positive integer `n`, the integer quotient of `⌊x⌋` by `n`
equals the floor of `x / n`, both sides lying in `ℤ`. -/
theorem floor_floorDiv (x : ℝ) (n : ℤ) (hn : 0 < n) :
    Int.floor x / n = ⌊x / (n : ℝ)⌋ :=
  sorry

/-- For positive integers `a`, `b`, and `c`, the iterated floor `⌊⌊a / b⌋ / c⌋` equals
`⌊a / (b * c)⌋`. -/
theorem floor_div_div_eq_floor_div_mul (a b c : ℕ) (hb : 0 < b) (hc : 0 < c) :
    ⌊(((a / b : ℕ) : ℝ) / (c : ℝ))⌋ = ⌊(a : ℝ) / ((b * c : ℕ) : ℝ)⌋ :=
  sorry

end Int
