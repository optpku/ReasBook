/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Exercise_10_3_8_RandomPrime

/-!
# Exercise 10.3.8: generating a random `ℓ`-bit prime

Source (Shoup, §10.3.3, "Generating a random `ℓ`-bit prime"): given an integer `ℓ ≥ 2`, generate
a random `ℓ`-bit prime, that is, a prime in the interval `[2 ^ (ℓ - 1), 2 ^ ℓ)`. The concrete
support set and the uniform probability law on it are owned by
`Ch10.randomBitPrimePrimes` and `Ch10.randomBitPrimeLaw` in the sibling module
`Ch10.Exercise_10_3_8_RandomPrime`; this file records the source-facing entry and its direct
membership, normalization and run-output bridges.
-/

open MeasureTheory

public section

namespace Ch10

/-- Exercise 10.3.8 (1): an integer `p` is an `ℓ`-bit prime exactly when
`2 ^ (ℓ - 1) ≤ p < 2 ^ ℓ` and `p` is prime. -/
theorem randomBitPrimeSet_iff (l p : ℕ) :
    p ∈ randomBitPrimePrimes l ↔ 2 ^ (l - 1) ≤ p ∧ p < 2 ^ l ∧ Nat.Prime p :=
  mem_randomBitPrimePrimes l p

/-- Exercise 10.3.8 (2): a uniformly random `ℓ`-bit prime is distributed by
`Ch10.randomBitPrimeLaw l`, the uniform probability law on the `ℓ`-bit primes, which for `ℓ ≥ 2`
has total mass one. -/
theorem randomBitPrimeLaw_univ_eq_one {l : ℕ} (hl : 2 ≤ l) :
    randomBitPrimeLaw l Set.univ = 1 :=
  randomBitPrimeLaw_univ hl

/-- Exercise 10.3.8 (2): the output of a run of Algorithm `RP′` is a random `ℓ`-bit prime in the
sense of the source, i.e. it lies in `randomBitPrimePrimes R.l`. -/
theorem RandomBitPrime.output_mem_randomBitPrimeSet {ε : Type u} [MeasurableSpace ε]
    (R : RandomBitPrime ε) (ω : ε) : R.out ω ∈ randomBitPrimePrimes R.l :=
  R.output_mem_randomBitPrimePrimes ω

end Ch10

end
