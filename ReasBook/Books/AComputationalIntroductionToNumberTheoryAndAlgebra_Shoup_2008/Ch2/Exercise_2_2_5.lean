/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.IntGCD

public section

/-!
# Exercise 2.2.5: congruent integers have the same gcd with the modulus

Let `a b n : ℤ` with `n > 0` and `a ≡ b [ZMOD n]`. The source shows that
`gcd (a, n) = gcd (b, n)`. The invariance statement is owned by
`Int.gcd_eq_gcd_of_modEq` in `ReasLib.NumberTheory.IntGCD`.
-/

/-
Exercise 2.2.5: for `a b n : ℤ` with `n > 0` and `a ≡ b [ZMOD n]`, we have
`gcd a n = gcd b n`.
-/
#check (Int.gcd_eq_gcd_of_modEq :
  ∀ (a b n : ℤ), 0 < n → a ≡ b [ZMOD n] → a.gcd n = b.gcd n)

-- Concrete instance: `10 ≡ 25 [ZMOD 15]` and `gcd 10 15 = 5 = gcd 25 15`.
example : (10 : ℤ).gcd 15 = (25 : ℤ).gcd 15 :=
  Int.gcd_eq_gcd_of_modEq 10 25 15 (by decide) (by decide)
