/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_6_RandomBitPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration

/-!
# Definition 10.3.6: Algorithm `RP′`

Source (Shoup, §10.3.3, Definition 10.3.6): for an integer `ℓ ≥ 2`, the procedure that repeatedly
generates a random `n` in the interval `{2^(ℓ-1), …, 2^ℓ - 1}` until `IsPrime(n)` returns `true`,
and then outputs `n`, is called *Algorithm `RP′`*.

The algorithm and its API live in the directly importable foundation module
`Ch10.Definition_10_3_6_RandomBitPrime`:

* `Ch10.RandomBitPrime`, one run of `RP′` on input `ℓ ≥ 2`, carrying the candidate interval, the
  uniform l-bit sampler, the `IsPrime` test slot wired into the restart-until-accept loop, the
  output and the failure-probability data;
* `Ch10.RandomBitPrime.ofCandidates`, the canonical restart-until-accept run with the uniform
  l-bit sampler and the test slot `accept` required to accept exactly the primes;
* `Ch10.ofMillerRabin_test` and `Ch10.millerRabinTest_of_prime`, the source's instantiation
  `IsPrime(·) = MR(·, k)` driven by an explicit residue-draw oracle
  `Ch10.RandomBitPrimeResidues`;
* `Ch10.RandomBitPrime.output_mem_candidates`, the unconditional output claim, and
  `Ch10.RandomBitPrime.failProb_eq_probCompositeRPBit`, the failure-probability claim, together
  with the bridge `Ch10.RandomBitPrime.toRPSetup` to `Ch9.RPSetup`.

Proposition 10.3.15 records the failure probability `γ′` of each call for this algorithm.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Ch10

universe u

variable {ε : Type u} [MeasurableSpace ε]

/-- Definition 10.3.6 (1): on input `ℓ ≥ 2`, Algorithm `RP′` samples `n` uniformly from the
`ℓ`-bit interval `{2^(ℓ-1), …, 2^ℓ - 1}`, i.e. with equal mass `(2^(ℓ-1))^^-1` on every
`n` with `2^(ℓ-1) ≤ n < 2^ℓ` and no mass elsewhere. -/
theorem randomBitPrime_sampler (R : RandomBitPrime ε) (n : ℕ) :
    R.P {ω | @_root_.cast R.run.Y ℕ R.run_Y_eq_nat (R.run.A ω) = n} =
      (if n < 2 ^ R.l ∧ 2 ^ (R.l - 1) ≤ n then (2 ^ (R.l - 1) : ℝ≥0∞)⁻¹ else 0) :=
  R.sample_apply n

/-- Definition 10.3.6 (2): the sampling range of Algorithm `RP′` on input `ℓ ≥ 2` is exactly the
`ℓ`-bit interval `Ch10.randomBitPrimeCandidates ℓ` of `{2^(ℓ-1), …, 2^ℓ - 1}`. -/
theorem randomBitPrime_candidates (R : RandomBitPrime ε) :
    (randomBitPrimeCandidates R.l).ncard = 2 ^ (R.l - 1) :=
  randomBitPrimeCandidates_card (Nat.le_trans (by decide : 1 ≤ 2) R.input_bound)

/-- Definition 10.3.6 (3): the loop of Algorithm `RP′` is repeated until `IsPrime(n)` returns
`true`, i.e. the test slot of the run accepts exactly the primes. -/
theorem randomBitPrime_test (R : RandomBitPrime ε) (n : ℕ) :
    R.accept n = true ↔ Nat.Prime n :=
  RandomBitPrime.accept_eq_true_iff R n

/-- Definition 10.3.6 (3): Algorithm `RP′` halts at its accepted iteration, whose drawn candidate
is the accepted output `n`; the loop output is the accepted l-bit value. -/
theorem randomBitPrime_loop_halts (R : RandomBitPrime ε) (ω : ε) :
    R.accept (R.out ω) = true ∧
      @_root_.cast R.run.Y ℕ R.run_Y_eq_nat (R.run.Y₁ ω) = R.out ω :=
  R.loop_halts ω

/-- Definition 10.3.6 (4): Algorithm `RP′` outputs the accepted `n`, so the output is an `ℓ`-bit
integer of the candidate interval `Ch10.randomBitPrimeCandidates ℓ`. -/
theorem randomBitPrime_output_mem_candidates (R : RandomBitPrime ε) (ω : ε) :
    R.out ω ∈ randomBitPrimeCandidates R.l :=
  RandomBitPrime.output_mem_candidates R ω

/-- Definition 10.3.6 (4): when the test slot of the run accepts the output `n`, that output is
prime, by the `IsPrime` slot `randomBitPrime_test`. No termination claim is made here. -/
theorem randomBitPrime_output_prime (R : RandomBitPrime ε) (ω : ε)
    (haccept_out : R.accept (R.out ω) = true) :
    Nat.Prime (R.out ω) :=
  (randomBitPrime_test R (R.out ω)).mp haccept_out

/-- RP′ stops at the first accepted candidate and may use either an exact
or a randomized primality test. The latter can accept a composite. -/
def randomBitPrimeWithTest (l fuel : ℕ) (candidates : ℕ → ℕ)
    (accepts : ℕ → ℕ → Bool) : Option ℕ :=
  ((List.range fuel).find? fun i =>
    decide (candidates i ∈ ANTLocal.PrimeGeneration.bitWindow l) &&
      accepts i (candidates i)).map candidates

theorem randomBitPrimeWithTest_first (l fuel : ℕ) (candidates : ℕ → ℕ)
    (accepts : ℕ → ℕ → Bool) (n : ℕ) :
    randomBitPrimeWithTest l fuel candidates accepts = some n ↔
      ∃ i < fuel, candidates i = n ∧ n ∈ ANTLocal.PrimeGeneration.bitWindow l ∧
        accepts i n = true ∧ ∀ j < i,
          candidates j ∉ ANTLocal.PrimeGeneration.bitWindow l ∨ accepts j (candidates j) = false :=
  sorry

end Ch10
end
