/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Nat.PrimeFin

/-!
# Powers of two dividing Euler's totient from odd prime divisors

Each odd prime divisor `p` of a natural number contributes a factor `2` to `p - 1`, hence to
Euler's totient `φ(n) = n.totient`. Consequently `r` distinct odd prime divisors give
`2 ^ r ∣ n.totient`.
-/

public section

namespace Nat

/-- If `n` is nonzero and every prime divisor of `n` is odd, then `2 ^ n.primeFactors.card`
divides Euler's totient `φ(n) = n.totient`. -/
theorem totient_two_pow_card_dvd_of_odd_primeFactors (n : ℕ) (hn : n ≠ 0)
    (hodd : ∀ p ∈ n.primeFactors, p ≠ 2) :
    2 ^ n.primeFactors.card ∣ n.totient :=
  sorry

/-- If `n` is nonzero, `r` is at most the number of prime divisors of `n`, and every prime
divisor of `n` is odd, then `2 ^ r` divides Euler's totient `φ(n) = n.totient`. -/
theorem totient_two_pow_dvd_of_le_card_odd_primeFactors {n r : ℕ} (hn : n ≠ 0)
    (hr : r ≤ n.primeFactors.card) (hodd : ∀ p ∈ n.primeFactors, p ≠ 2) :
    2 ^ r ∣ n.totient :=
  sorry

/-- If `n` is nonzero and `es` is a finite set of odd primes each dividing `n`, then
`2 ^ es.card` divides Euler's totient `φ(n) = n.totient`. -/
theorem totient_two_pow_dvd_of_finset_odd_primes {n : ℕ} {es : Finset ℕ} (hn : n ≠ 0)
    (hprime : ∀ p ∈ es, p.Prime) (hodd : ∀ p ∈ es, p ≠ 2) (hdvd : ∀ p ∈ es, p ∣ n) :
    2 ^ es.card ∣ n.totient :=
  sorry

end Nat

end
