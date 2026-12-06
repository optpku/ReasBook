/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.TotientTwoPowDvd

/-!
# Exercise 2.6.2: `2 ^ r ∣ φ(n)` for `r` distinct odd prime divisors

The source asks to show that if `n` is divisible by `r` distinct odd primes, then
`2 ^ r ∣ φ(n)`, where `φ` is Euler's totient.

The dictionary is:

- `φ` ↦ `Nat.totient`;
- "divisible by `r` distinct primes" ↦ `r ≤ n.primeFactors.card`, the canonical `Finset` of
  distinct prime divisors of `n`;
- "odd" ↦ `p ≠ 2` for prime `p`.

The oddness hypothesis is necessary: `n = 6`, `r = 2` gives `φ(6) = 2`, but `4 ∤ 2`. The
statement is proved in `Nat.totient_two_pow_dvd_of_le_card_odd_primeFactors`.
-/

/- Exercise 2.6.2: if `n` is nonzero, `r ≤ n.primeFactors.card`, and all prime divisors of
`n` are distinct odd primes, then `2 ^ r ∣ n.totient`, the Euler totient of `n`. -/
/- The odd prime divisors are a selected finite set. The integer n may be even. -/
#check (Nat.totient_two_pow_dvd_of_finset_odd_primes :
  ∀ {n : ℕ} {es : Finset ℕ}, n ≠ 0 →
    (∀ p ∈ es, p.Prime) → (∀ p ∈ es, p ≠ 2) → (∀ p ∈ es, p ∣ n) →
    2 ^ es.card ∣ n.totient)
