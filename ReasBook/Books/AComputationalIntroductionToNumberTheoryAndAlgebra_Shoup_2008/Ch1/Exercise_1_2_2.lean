/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD

public section

/-!
# Exercise 1.2.2

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 27.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 27.




Here `Int.gcd` is the greatest common divisor of two integers, returned as a natural number, and
`|a|` is `Int.natAbs a`. Each clause is exactly an existing canonical lemma of the core
`Int.gcd` API, so this item is canonical reuse: the anchors are checked below and the clauses are
restated as unnamed examples, with no new declarations or aliases.
-/

#check Int.gcd_comm
#check Int.gcd_eq_natAbs_left_iff_dvd
#check @Int.gcd_zero_right
#check @Int.gcd_self
#check @Int.gcd_one_right
#check Int.gcd_mul_left

example (a b : ℤ) : Int.gcd a b = Int.gcd b a := Int.gcd_comm a b

example (a b : ℤ) : Int.gcd a b = a.natAbs ↔ a ∣ b := Int.gcd_eq_natAbs_left_iff_dvd

example (a : ℤ) : Int.gcd a 0 = a.natAbs := Int.gcd_zero_right a

example (a : ℤ) : Int.gcd a a = a.natAbs := Int.gcd_self

example (a : ℤ) : Int.gcd a 1 = 1 := Int.gcd_one_right a

example (a b c : ℤ) :
    Int.gcd (c * a) (c * b) = c.natAbs * Int.gcd a b := Int.gcd_mul_left c a b

end
