/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.IntGCD

/-!
# Exercise 1.2.5: coprimality via common prime divisors

Two integers are relatively prime if and only if there is no one prime that divides both of them.
-/

public section

/- Exercise 1.2.5: two integers are relatively prime if and only if there is no one prime that
divides both of them. "Relatively prime" is rendered by `IsCoprime m n`, equivalent to
`Int.gcd m n = 1`, and "prime" by `Prime` on `ℤ`. The statements are owned by
`ReasLib.NumberTheory.IntGCD`. -/
#check (Int.isCoprime_iff_no_prime_dvd_both :
  ∀ {m n : ℤ}, IsCoprime m n ↔ ∀ p : ℤ, Prime p → ¬(p ∣ m ∧ p ∣ n))
#check (Int.not_isCoprime_iff_exists_prime_dvd_both :
  ∀ {m n : ℤ}, ¬IsCoprime m n ↔ ∃ p : ℤ, Prime p ∧ p ∣ m ∧ p ∣ n)
#check (Int.isCoprime_of_no_prime_dvd_both :
  ∀ {m n : ℤ}, (∀ p : ℤ, Prime p → ¬(p ∣ m ∧ p ∣ n)) → IsCoprime m n)
#check (Int.isCoprime_implies_no_prime_dvd_both :
  ∀ {m n : ℤ}, IsCoprime m n → ∀ p : ℤ, Prime p → ¬(p ∣ m ∧ p ∣ n))

end
