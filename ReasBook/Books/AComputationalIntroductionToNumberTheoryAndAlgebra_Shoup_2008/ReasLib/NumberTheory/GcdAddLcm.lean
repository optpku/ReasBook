/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.GCD.Basic

/-!
# The gcd of a sum with a least common multiple

For integers `a` and `b`, the greatest common divisor of `a + b` with the least common multiple of
`a` and `b` coincides with the greatest common divisor of `a` and `b`:

`gcd(a + b, lcm(a, b)) = gcd(a, b)`.

Both sides use the non-negative representatives, so on `ℤ` they are the `ℕ`-valued functions
`Int.gcd` and `Int.lcm`, and the identity is the transport of the analogous statement for natural
numbers.
-/

@[expose] public section

namespace Int

/-- For all integers `a` and `b`, the greatest common divisor of `a + b` with the least common
multiple of `a` and `b` equals the greatest common divisor of `a` and `b`. -/
theorem gcd_add_lcm (a b : ℤ) : Int.gcd (a + b) (Int.lcm a b) = Int.gcd a b := sorry

end Int

namespace Nat

/-- For all natural numbers `a` and `b`, the greatest common divisor of `a + b` with the least
common multiple of `a` and `b` equals the greatest common divisor of `a` and `b`. -/
theorem gcd_add_lcm (a b : ℕ) : Nat.gcd (a + b) (Nat.lcm a b) = Nat.gcd a b := sorry

end Nat

end
