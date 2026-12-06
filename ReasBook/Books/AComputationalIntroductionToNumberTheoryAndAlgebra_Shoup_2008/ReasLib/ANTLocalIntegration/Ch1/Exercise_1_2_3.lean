/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.EuclideanDomain

/-!
# Exercise 1.2.3: reducing a pair by its gcd yields a relatively prime pair

For all integers `a, b` with `d := gcd (a, b) ≠ 0`, the reduced pair `(a / d, b / d)` is relatively
prime: `gcd (a / d, b / d) = 1`. The source states this over `ℤ` using the integer `Int.gcd`, so the
main entry keeps exactly the source hypothesis `Int.gcd a b ≠ 0` and the source conclusion. The
canonical owners reused here are `Int.gcd_ediv_gcd_ediv_gcd` (whose hypothesis is `0 < Int.gcd i j`,
interderivable with `Int.gcd a b ≠ 0` via `Int.gcd_pos_iff`) and, on the `IsCoprime` side,
`Int.isCoprime_iff_gcd_eq_one`. The general `EuclideanDomain`/`GCDMonoid` analogue
`isCoprime_div_gcd_div_gcd_of_gcd_ne_zero` is recorded only as a `#check` bridge.
-/

public section

namespace Int

/-- Exercise 1.2.3. For all integers `a, b` with `d := Int.gcd a b ≠ 0`, the reduced pair
`(a / d, b / d)` is relatively prime, i.e. `Int.gcd (a / Int.gcd a b) (b / Int.gcd a b) = 1`.
This is the source assertion with the hypothesis spelled as the source's `d ≠ 0`; it is the
`≠ 0` form of the canonical `Int.gcd_ediv_gcd_ediv_gcd` via `Int.gcd_pos_iff`. -/
theorem gcd_ediv_gcd_ediv_eq_one (a b : ℤ) (h : Int.gcd a b ≠ 0) :
    Int.gcd (a / Int.gcd a b) (b / Int.gcd a b) = 1 := sorry

/-- The `IsCoprime` rendering of Exercise 1.2.3: if `Int.gcd a b ≠ 0` then the reduced pair
`(a / Int.gcd a b, b / Int.gcd a b)` is coprime. This is the mathlib coprimality dictionary for
`Int.gcd_ediv_gcd_ediv_eq_one`, matching the source's "relatively prime" wording through
`Int.isCoprime_iff_gcd_eq_one`. -/
theorem isCoprime_ediv_gcd_ediv_gcd (a b : ℤ) (h : Int.gcd a b ≠ 0) :
    IsCoprime (a / Int.gcd a b) (b / Int.gcd a b) := sorry

/-- The source hypothesis `Int.gcd a b ≠ 0` is equivalent to `0 < Int.gcd a b`, the exact form
used by the canonical `Int.gcd_ediv_gcd_ediv_gcd`. -/
theorem gcd_ne_zero_iff_pos (a b : ℤ) : Int.gcd a b ≠ 0 ↔ 0 < Int.gcd a b := sorry

end Int

-- Canonical owners reused by this exercise (documentation, not new declarations).
#check @Int.gcd_ediv_gcd_ediv_gcd
#check @Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left
#check @Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right
#check @Int.gcd_pos_iff
#check @Int.gcd_eq_zero_iff
#check @Int.isCoprime_iff_gcd_eq_one
#check @isCoprime_div_gcd_div_gcd_of_gcd_ne_zero
