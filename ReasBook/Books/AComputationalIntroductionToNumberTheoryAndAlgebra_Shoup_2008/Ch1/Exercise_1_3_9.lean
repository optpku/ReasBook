/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.GcdAddLcm

/-!
# Exercise 1.3.9

For all integers `a, b`, the greatest common divisor of `a + b` with the least common multiple of
`a` and `b` equals the greatest common divisor of `a` and `b`.
-/

public section

/- Exercise 1.3.9: for all integers `a` and `b`, the greatest common divisor of `a + b` with the
least common multiple of `a` and `b` equals the greatest common divisor of `a` and `b`. -/
#check (Int.gcd_add_lcm : ∀ (a b : ℤ), Int.gcd (a + b) (Int.lcm a b) = Int.gcd a b)

end
