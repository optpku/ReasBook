/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_6_3_PrimePair

/-!
# Exercise 2.6.3 (source Exercise 2.25): the prime-pair totient formula

The source defines `φ₂(n)` to be the number of integers `a ∈ {0, …, n - 1}` such that
`gcd(a, n) = gcd(a + 1, n) = 1`, and asks to show that if `n = p₁ ^ e₁ ⋯ pᵣ ^ eᵣ` is the
factorization of `n` into primes, then

`φ₂(n) = n ∏ i ∈ {1,…,r}, (1 - 2 / pᵢ)`.

The counting function `Nat.primePairTotient` is owned by `Ch2.Exercise_2_6_3_PrimePair`. Unlike
Euler's `Nat.totient`, `φ₂` is a genuinely distinct arithmetic function with its own Euler-product
`n ∏ i, (1 - 2 / pᵢ)` over the prime divisors of `n`; it is not the totient of `4 n` or of any other
number, so no reduced totient owner is invoked here.

The source's factorization `n = p₁ ^ e₁ ⋯ pᵣ ^ eᵣ` is carried by a `Finset`-indexed family
`p : ι → ℕ` with exponent function `e : ι → ℕ` over an index type `ι`, subject to the source
hypotheses: `n ≠ 0`, each `p i` prime and pairwise coprime over `t` (the primes `pᵢ` are pairwise
distinct), each exponent `e i` positive, and the prime powers multiplying back to `n`. This is the
same factorization surface used by the sibling item `Ch2.Theorem_2_6_3`. The formula is stated in
the rational carrier `ℚ`, since `2 / pᵢ` is a rational number.
-/

public section

universe u

namespace Nat

/-- Exercise 2.6.3 (1): the source's formula `φ₂(n) = n ∏ i ∈ t, (1 - 2 / pᵢ)`. If
`n = ∏ i ∈ t, p i ^ e i` is the factorization of `n ≠ 0` into primes — `p i` prime and pairwise
coprime over `t` (the primes `p i` pairwise distinct), each listed prime occurring in `n` with
positive exponent (`0 < e i`), and the prime powers multiplying back to `n` — then the prime-pair
totient `φ₂(n)` equals `n * ∏ i ∈ t, (1 - 2 / (p i : ℚ))`, the source's exact multiplicand
`1 - 2 / pᵢ`. The pairwise-coprime and positivity hypotheses are part of the source's "factorization
into primes": without them the displayed product double-counts a repeated prime and the identity
fails. -/
theorem primePairTotient_eq_mul_prod_one_sub_two_div {ι : Type u} {p : ι → ℕ} {e : ι → ℕ}
    {t : Finset ι} {n : ℕ} (hn : n ≠ 0) (hp : ∀ i ∈ t, (p i).Prime)
    (hcop : (t : Set ι).Pairwise fun i j ↦ Nat.Coprime (p i) (p j))
    (he : ∀ i ∈ t, 0 < e i)
    (hfac : n = ∏ i ∈ t, p i ^ e i) :
    (n.primePairTotient : ℚ) = n * ∏ i ∈ t, (1 - 2 / (p i : ℚ)) :=
  sorry

/-- Exercise 2.6.3 (2): the value at `1`. The single integer `a ∈ {0}` has
`gcd(0, 1) = 1 = gcd(1, 1)`, so `φ₂(1) = 1`; this is the unit case of the counting function. -/
theorem primePairTotient_one : primePairTotient 1 = 1 :=
  sorry

end Nat

end

/-! Canonical tools reused by the source derivation, recorded for reuse:

* `Nat.card` — the cardinality of the internal subtype carrier of `Nat.primePairTotient`, the same
  counting style used by `Nat.totient_eq_card_lt_and_coprime`.
* `Nat.Coprime` — the `gcd(a, n) = 1` condition of the source's defining range and the
  pairwise-coprimality of the factorized primes.
* `Finset.prod` — the finite product `∏ i ∈ t, (1 - 2 / (p i : ℚ))` of the source formula.
* `Set.Pairwise` — the source's "pairwise distinct primes" condition over the index set `t` of the
  factorization. -/

#check Nat.card
#check Nat.Coprime
#check Finset.prod
#check Set.Pairwise
