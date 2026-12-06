/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_6_RandomBitPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_13_PrimeInterval
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.Measure.Map

/-!
# The uniform law on the `ℓ`-bit primes

Source (Shoup, §10.3.3, "Generating a random `ℓ`-bit prime"): for an integer `ℓ ≥ 2`, an `ℓ`-bit
prime is a prime in the interval `[2 ^ (ℓ - 1), 2 ^ ℓ)`. This module owns the concrete support set
`Ch10.randomBitPrimePrimes l` and the uniform probability law `Ch10.randomBitPrimeLaw l` on it,
sitting on the candidate interval `Ch10.randomBitPrimeCandidates l` of Algorithm `RP′` and the
ℓ-bit prime count `Ch10.twoPowPrimeCount l`. It also records the support, mass, normalization,
nonemptiness, cardinality and run-output bridges of the law.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Ch10

/-- The `ℓ`-bit primes: the primes `p` with `2 ^ (l - 1) ≤ p < 2 ^ l`, i.e. the prime members of
the candidate interval of Algorithm `RP′`. -/
def randomBitPrimePrimes (l : ℕ) : Set ℕ :=
  {p | p ∈ randomBitPrimeCandidates l ∧ Nat.Prime p}

/-- The prime support of the `ℓ`-bit law lies in the `ℓ`-bit candidate interval. -/
theorem randomBitPrimePrimes_subset_candidates (l : ℕ) :
    randomBitPrimePrimes l ⊆ randomBitPrimeCandidates l := fun _ hp ↦ hp.1

/-- The `ℓ`-bit primes are finite, since they lie in the finite candidate interval. -/
theorem randomBitPrimePrimes_finite (l : ℕ) : (randomBitPrimePrimes l).Finite :=
  (randomBitPrimeCandidates_finite l).subset (randomBitPrimePrimes_subset_candidates l)

/-- Membership in the `ℓ`-bit prime set: `p` is an `ℓ`-bit prime exactly when
`2 ^ (l - 1) ≤ p < 2 ^ l` and `p` is prime. -/
theorem mem_randomBitPrimePrimes (l p : ℕ) :
    p ∈ randomBitPrimePrimes l ↔ 2 ^ (l - 1) ≤ p ∧ p < 2 ^ l ∧ Nat.Prime p := by
  have hc := (mem_randomBitPrimeCandidates l p)
  refine ⟨?_, ?_⟩
  · exact fun h ↦ ⟨hc.mp h.1 |>.1, hc.mp h.1 |>.2, h.2⟩
  · exact fun h ↦ ⟨hc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩

/-- The subtype of `ℓ`-bit primes carries a finite measurable space, so the uniform law of this
subtype is a well-defined probability law and its image under the coercion is a law on `ℕ`. -/
noncomputable instance instFintypeRandomBitPrimePrimesSubtype (l : ℕ) :
    Fintype {p : ℕ // p ∈ randomBitPrimePrimes l} :=
  Set.Finite.fintype (randomBitPrimePrimes_finite l)

/-- The `ℓ`-bit prime set is nonempty for `l ≥ 2`: Bertrand's postulate supplies a prime in
`(2 ^ (l - 1), 2 ^ l)` for `l ≥ 2`. -/
theorem randomBitPrimePrimes_nonempty {l : ℕ} (hl : 2 ≤ l) :
    (randomBitPrimePrimes l).Nonempty := sorry

/-- The count of `ℓ`-bit primes is the source's prime-counting datum
`π(2 ^ l) - π(2 ^ (l - 1))`, owned by `Ch10.twoPowPrimeCount`. -/
theorem randomBitPrimePrimes_card (l : ℕ) :
    (randomBitPrimePrimes l).ncard = twoPowPrimeCount l := sorry

/-- The uniform law on the `ℓ`-bit primes: the uniform probability measure on the finite subtype
`{p // p ∈ randomBitPrimePrimes l}`, pushed forward to `ℕ` along the coercion. On an `ℓ`-bit prime
this law gives the mass `(π(2 ^ l) - π(2 ^ (l - 1)))⁻¹`, and it vanishes off the `ℓ`-bit primes. -/
noncomputable def randomBitPrimeLaw (l : ℕ) : Measure ℕ :=
  (uniformOn Set.univ : Measure {p : ℕ // p ∈ randomBitPrimePrimes l}).map Subtype.val

/-- The `ℓ`-bit prime law is supported on the `ℓ`-bit primes: a measurable set has positive mass
only if it meets `randomBitPrimePrimes l`. -/
theorem randomBitPrimeLaw_apply_eq_zero_of_disjoint {l : ℕ} {s : Set ℕ} (hs : MeasurableSet s)
    (hdisj : Disjoint s (randomBitPrimePrimes l)) : randomBitPrimeLaw l s = 0 := sorry

/-- The mass law of the `ℓ`-bit prime law: for an `ℓ`-bit prime `p`, the singleton `{p}` has mass
the reciprocal of the number of `ℓ`-bit primes, `(π(2 ^ l) - π(2 ^ (l - 1)))⁻¹`. -/
theorem randomBitPrimeLaw_singleton_apply {l p : ℕ} (hp : p ∈ randomBitPrimePrimes l) :
    randomBitPrimeLaw l {p} = ((twoPowPrimeCount l : ℝ≥0∞))⁻¹ := sorry

/-- The `ℓ`-bit prime law is a probability measure for `l ≥ 2`, since the `ℓ`-bit prime set is
finite and nonempty. -/
theorem randomBitPrimeLaw_isProbabilityMeasure {l : ℕ} (hl : 2 ≤ l) :
    IsProbabilityMeasure (randomBitPrimeLaw l) := sorry

/-- The laws of `ℓ`-bit primes have total mass one for every bit length `l`. -/
theorem randomBitPrimeLaw_univ {l : ℕ} (hl : 2 ≤ l) : randomBitPrimeLaw l Set.univ = 1 := sorry

end Ch10

namespace Ch10.RandomBitPrime

variable {ε : Type u} [MeasurableSpace ε]

/-- The test slot of `RP′` accepts exactly the `ℓ`-bit candidates in `randomBitPrimePrimes l`: an
`ℓ`-bit candidate `n` is accepted by `IsPrime` if and only if `n` lies in the `ℓ`-bit prime set. -/
theorem accept_mem_primes (R : RandomBitPrime ε) {n : ℕ}
    (hn : n ∈ randomBitPrimeCandidates R.l) (hacc : R.accept n = true) :
    n ∈ randomBitPrimePrimes R.l :=
  ⟨hn, (R.accept_eq_true_iff n).mp hacc⟩

/-- The output of a run of `RP′` is an `ℓ`-bit prime: every halting output lies in the `ℓ`-bit
candidate interval and is prime. -/
theorem output_mem_randomBitPrimePrimes (R : RandomBitPrime ε) (ω : ε) :
    R.out ω ∈ randomBitPrimePrimes R.l :=
  ⟨R.output_mem_candidates ω, R.output_prime ω⟩

end Ch10.RandomBitPrime

end
