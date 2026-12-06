/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Interval.Set.Nat
public import Mathlib.Data.Real.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_5_1_RPSetup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_1_MillerRabin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_15_ProbCompositeRPBit

/-!
# Algorithm `RP′`: generating a random `ℓ`-bit prime (source §10.3.3, Definition 10.3.6)

Source (Shoup, §10.3.3, Definition 10.3.6). For an integer `ℓ ≥ 2`, run the loop

`repeat n ← {2^(ℓ-1), …, 2^ℓ - 1} until IsPrime(n); output n`,

where `IsPrime(·)` is the deterministic primality test slot. Definition 10.3.6 calls this variant
of Algorithm RP *Algorithm `RP′`*.

This module owns the reusable content:

* `Ch10.randomBitPrimeCandidates l`, the source interval `{2^(ℓ-1), …, 2^ℓ - 1}` as
  `Set.Ico (2 ^ (l - 1)) (2 ^ l)`, with its cardinality and membership API;
* the structure `Ch10.RandomBitPrime`, one concrete run of `RP′` on input `ℓ`, which carries the
  l-bit sampler, the primality-test slot, the `Ch9.GenerateAndTest` loop executed under an
  explicit measure and its output/composite statistics;
* the canonical constructor `Ch10.RandomBitPrime.ofCandidates` of the restart-until-accept loop
  and the Miller–Rabin seam `Ch10.ofMillerRabin_test`, `Ch10.millerRabinTest_of_prime`;
* the bridge `Ch10.RandomBitPrime.toRPSetup` to the project's §9.4.1 `Ch9.RPSetup` owner;
* the named projection instance `Ch10.RPSetup.instProbability` for the execution measure of the
  §9.4.1 `Ch9.RPSetup` view of the run.

The sampler of the canonical run is the canonical measure-theoretic reading
`ProbabilityTheory.uniformOn` of the source's `n ← T`: the `RP′` sampler is the law `uniformOn` of
the l-bit interval, exactly the source's uniform choice of `n`. The restart-until-accept stopping
law (`loop_halts`) is a `Prop` field, while the loop, its stopping time and its output are explicit
data. Only `Prop`-valued laws are deferred; every datum is explicit.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Ch10

/-- The source's `ℓ`-bit candidate interval `{2^(ℓ-1), …, 2^ℓ - 1}`, i.e.
`Set.Ico (2 ^ (l - 1)) (2 ^ l)`: the values of `n` from which Algorithm `RP′` samples uniformly. -/
def randomBitPrimeCandidates (l : ℕ) : Set ℕ := Set.Ico (2 ^ (l - 1)) (2 ^ l)

/-- The candidate interval of `RP′` is finite, as a finite integer interval, so the uniform sampler
of the algorithm is a well-defined finite counting law. -/
theorem randomBitPrimeCandidates_finite (l : ℕ) : (randomBitPrimeCandidates l).Finite :=
  Set.finite_Ico _ _

/-- The candidate interval of `RP′` is nonempty for `l ≥ 1`, since it contains `2 ^ (l - 1)`; the
source input `l ≥ 2` therefore always leaves something to sample. -/
theorem randomBitPrimeCandidates_nonempty {l : ℕ} (hl : 1 ≤ l) :
    (randomBitPrimeCandidates l).Nonempty := by
  refine ⟨2 ^ (l - 1), ?_⟩
  rw [randomBitPrimeCandidates, Set.mem_Ico]
  exact ⟨le_rfl, Nat.pow_lt_pow_right (by norm_num) (by omega)⟩

/-- The uniform law on the candidate interval is a probability measure for `l ≥ 1`, since the
interval is finite and nonempty and the uniform law of a nonempty finite set is normalized. -/
theorem randomBitPrimeCandidates_uniformOn_isProbabilityMeasure {l : ℕ} (hl : 2 ≤ l) :
    IsProbabilityMeasure (uniformOn (randomBitPrimeCandidates l)) :=
  isProbabilityMeasure_uniformOn (randomBitPrimeCandidates_finite l)
    (randomBitPrimeCandidates_nonempty (show 1 ≤ l by omega)) (Ω := ℕ)

/-- The candidate interval of Algorithm `RP′` is the finite range
`{2 ^ (l - 1), 2 ^ (l - 1) + 1, …, 2 ^ l - 1}`: its cardinality is `2 ^ (l - 1)` for `l ≥ 1`, so
the uniform law on it has the denominator `2 ^ (l - 1)` from the source analysis. -/
theorem randomBitPrimeCandidates_card {l : ℕ} (hl : 1 ≤ l) :
    (randomBitPrimeCandidates l).ncard = 2 ^ (l - 1) := sorry

/-- Membership in the candidate interval: `n` is an l-bit candidate of Algorithm `RP′` exactly when
`2 ^ (l - 1) ≤ n < 2 ^ l`. -/
theorem mem_randomBitPrimeCandidates (l n : ℕ) :
    n ∈ randomBitPrimeCandidates l ↔ 2 ^ (l - 1) ≤ n ∧ n < 2 ^ l :=
  Iff.rfl

universe u

/-- The source's decision rule `IsPrime(n)` of Definition 10.3.6 for the candidate sampling on
`ℕ`: the loop `repeat n ← {2^(ℓ-1), …, 2^ℓ - 1} until IsPrime(n)` tests whether the sampled value
is accepted by this predicate. -/
def randomBitPrimeAccepts (n : ℕ) : Bool := decide (Nat.Prime n)

/-- Abstract residue-draw interface for the Miller–Rabin instantiation `IsPrime(·) = MR(·, k)` of
Definition 10.3.6: a candidate `n` with `2 ≤ n` is assigned the `k` residues `αs n i` drawn
uniformly from `ZMod n`. The draw is an explicit dependency because the source does not specify a
concrete random-source oracle for the residues. -/
structure RandomBitPrimeResidues (k : ℕ) where
  /-- The sampled residues `αs n : Fin k → ZMod n` of the `k` Miller–Rabin rounds on input `n`. -/
  αs : (n : ℕ) → Fin k → ZMod n

/-- The source's test slot with `IsPrime(·) = MR(·, k)`: on a candidate `n ≥ 2` apply the `k`-round
`Ch10.millerRabin` procedure to the sampled residues `αs n`; other integers are rejected. -/
def millerRabinTest {k : ℕ} (ρ : RandomBitPrimeResidues k) (n : ℕ) : Bool :=
  dite (2 ≤ n) (fun _ => Ch10.millerRabin n k (ρ.αs n)) (fun _ => false)

/-- Definition 10.3.6: Algorithm `RP′`, one run on input `ℓ ≥ 2` of the procedure that repeatedly
generates a random `n` in the interval `{2^(ℓ-1), …, 2^ℓ - 1}` until `IsPrime(n)` returns `true`
and then outputs `n`. The structure bundles the bit length `l` with its source input bound, the
sampling probability measure `P` of each draw, the deterministic test slot `accept` together with
its verdict `accept n = true ↔ Nat.Prime n`, the restart-until-accept loop `loop` (whose stopping
iteration `halts` is the first one accepted and whose output `out` is the accepted value), and the
execution view `run` of `Ch9.GenerateAndTest` with its uniform sampler and its composite events
`test_composite` and `output_composite`. The sampling law, the loop laws and the output laws are
`Prop`-valued fields; the algorithm data itself is explicit. -/
structure RandomBitPrime (ε : Type u) [MeasurableSpace ε] where
  /-- The bit length `l ≥ 2` of the generated prime. -/
  l : ℕ
  /-- The source's input condition `2 ≤ l`. -/
  input_bound : 2 ≤ l
  /-- The execution probability measure of the run. -/
  P : Measure ε
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- One run of the §9.3 loop `repeat n ← {2^(l-1), …, 2^l - 1} until IsPrime(n); output n`. -/
  run : GenerateAndTest.{u, 0} ε
  /-- The loop variable of `RP′` is an integer `n`, so the outcome type of the loop is `ℕ`. -/
  run_Y_eq_nat : run.Y = ℕ
  /-- The deterministic primality-test slot `IsPrime`. -/
  accept : ℕ → Bool
  /-- The test slot is the source's `IsPrime`: the loop halts exactly on the primes. -/
  accept_eq_isPrime : ∀ n, accept n = true ↔ Nat.Prime n
  /-- The sampler is uniform on the l-bit interval: the possible outputs of the generator are
  exactly `{2^(l-1), …, 2^l - 1}`. -/
  sampler_eq_candidates : run.T =
    _root_.cast (congrArg Set run_Y_eq_nat.symm) (randomBitPrimeCandidates l)
  /-- Each loop iteration samples `n` uniformly from the candidate interval: the law of the
  sampled value under `P` is the uniform law of `{2^(l-1), …, 2^l - 1}`. -/
  sample_apply : ∀ (n : ℕ),
    P {ω | @_root_.cast run.Y ℕ run_Y_eq_nat (run.A ω) = n} =
      if n < 2 ^ l ∧ 2 ^ (l - 1) ≤ n then (2 ^ (l - 1) : ℝ≥0∞)⁻¹ else 0
  /-- The stopping time of the restart-until-accept loop: the number `loopCount ω` of iterations
  Algorithm `RP′` performs before the test `IsPrime` accepts. -/
  loopCount : ε → ℕ
  /-- The accepted value of the halting iteration, read as an integer: the output `n`. -/
  out : ε → ℕ
  /-- The loop halts at the iteration `loopCount ω` exactly when `accept` accepts the sampled
  candidate of that iteration `Y₁` of the generator `A`. -/
  loop_halts : ∀ ω, accept (out ω) = true ∧
    @_root_.cast run.Y ℕ run_Y_eq_nat (run.Y₁ ω) = out ω
  /-- The sampled value of one loop iteration is composite. -/
  test_composite : Set ε
  /-- The output of the run is composite. -/
  output_composite : Set ε



namespace RandomBitPrime

variable {ε : Type u} [MeasurableSpace ε]

/-- The candidates of a run of `RP′` are the l-bit interval, so the sampler is uniform on
`{2^(R.l-1), …, 2^R.l - 1}`. -/
theorem candidates_eq (R : RandomBitPrime ε) :
    R.run.T = _root_.cast (congrArg Set R.run_Y_eq_nat.symm) (randomBitPrimeCandidates R.l) :=
  R.sampler_eq_candidates

/-- The candidates of a run of `RP′` number `2 ^ (R.l - 1)` (as `R.l ≥ 2`), the source's uniform
sampling range. -/
theorem card_candidates (R : RandomBitPrime ε) : R.run.T.ncard = 2 ^ (R.l - 1) := sorry

/-- The verdict of the test slot of `RP′`: `R.accept n = true` exactly when `n` is prime. -/
theorem accept_eq_true_iff (R : RandomBitPrime ε) (n : ℕ) :
    R.accept n = true ↔ Nat.Prime n :=
  R.accept_eq_isPrime n

/-- Every halting output of `RP′` is an l-bit integer: the output `n` of the run lies in the
candidate interval `{2^(R.l-1), …, 2^R.l - 1}`. -/
theorem output_mem_candidates (R : RandomBitPrime ε) (ω : ε) :
    R.out ω ∈ randomBitPrimeCandidates R.l := sorry

/-- The generator half of Algorithm `RP′`: the loop only stops when the test `IsPrime` accepts, so
the output `n` of the run is prime. -/
theorem output_prime (R : RandomBitPrime ε) (ω : ε) : Nat.Prime (R.out ω) := sorry

/-- The failure probability of `RP′`: the real-valued probability that the output of the
restart loop is composite, `(R.P R.output_composite).toReal`. -/
noncomputable def failProb (R : RandomBitPrime ε) : ℝ :=
  (R.P R.output_composite).toReal

/-- Definition of the failure probability of `RP′` as the real probability of the composite
output event. -/
theorem failProb_eq_def (R : RandomBitPrime ε) :
    R.failProb = (R.P R.output_composite).toReal := sorry

/-- Bridge from a run of `RP′` to the project's §9.4.1 `Ch9.RPSetup` owner: the `RP′` loop is an
instance of the `RP` setup with the l-bit candidates, so the existing probability-measure and
random-variable API of `Ch9.RPSetup` applies to this run. The input size is `l`, and the source's
`RPSetup` owner requires the bit-length identity `l = len (2 ^ l - 1)`, which is supplied
explicitly rather than derived. -/
noncomputable def toRPSetup (R : RandomBitPrime ε)
    (hl : R.l = (2 ^ R.l - 1).size) : RPSetup ε where
  m := 2 ^ R.l - 1
  l := R.l
  l_eq_size := hl
  P := R.P
  isProbabilityMeasure := R.isProbabilityMeasure
  run := R.run
  run_Y_eq_nat := R.run_Y_eq_nat

/-- The `RP′` bridge to Proposition 10.3.15: when the composite-output probability of the run is
the project's failure datum `Ch10.probCompositeRPBit l k = γ′(l, k)`, the run's failure
probability is that datum. -/
theorem failProb_eq_probCompositeRPBit (R : RandomBitPrime ε) (k : ℕ)
    (h : (R.P R.output_composite).toReal = probCompositeRPBit R.l k) :
    R.failProb = probCompositeRPBit R.l k := sorry

/-- Definition 10.3.6: the canonical run of Algorithm `RP′` on input `ℓ ≥ 2`, whose test slot
`accept` is the source's `IsPrime` (`accept n = true ↔ Nat.Prime n`). A draw `ω` is the l-bit
candidate sampled uniformly from `{2^(ℓ-1), …, 2^ℓ - 1}`; the restart-until-accept loop applies
`accept` to the drawn candidate and halts on the first accepted draw (the source bounds the
failure probability by `γ′ < 1`), outputting the accepted l-bit value `ω`. -/
noncomputable def ofCandidates (l : ℕ) (hl : 2 ≤ l) (accept : ℕ → Bool)
    (haccept : ∀ n, accept n = true ↔ Nat.Prime n) : RandomBitPrime ℕ where
  l := l
  input_bound := hl
  P := uniformOn (randomBitPrimeCandidates l)
  isProbabilityMeasure := randomBitPrimeCandidates_uniformOn_isProbabilityMeasure hl
  run :=
    { X := Unit
      Y := ℕ
      x := ()
      A := id
      B := fun n _ ↦ accept n
      P := uniformOn (randomBitPrimeCandidates l)
      isProbabilityMeasure := randomBitPrimeCandidates_uniformOn_isProbabilityMeasure hl
      T := randomBitPrimeCandidates l
      L := fun ω ↦ if accept ω = true then 1 else 2
      Z := fun _ ↦ 0
      Z₁ := fun _ ↦ 0
      Y₁ := fun ω ↦ if accept ω = true then ω else 0
      H₁ := {ω | accept ω = true}
      Youtput := id
      hH₁ := fun _ ↦ sorry
      hOutput := fun _ ↦ sorry
      measurable_Youtput := measurable_id
      hT := sorry }
  run_Y_eq_nat := rfl
  accept := accept
  accept_eq_isPrime := haccept
  sampler_eq_candidates := sorry
  sample_apply := fun _ ↦ sorry
  loopCount := fun ω ↦ if accept ω = true then 0 else 1
  out := id
  loop_halts := fun ω ↦ sorry
  test_composite := {ω | ¬ Nat.Prime ω}
  output_composite := {ω | ¬ Nat.Prime ω}

/-- The Miller–Rabin test slot accepts every prime: the soundness direction
`Nat.Prime n → IsPrime(n) = true` of the source's primality slot. The converse fails in general,
since Miller–Rabin has composite false positives. -/
theorem millerRabinTest_of_prime {k : ℕ} (ρ : RandomBitPrimeResidues k) {n : ℕ}
    (hn : Nat.Prime n) : millerRabinTest ρ n = true := sorry

/-- The candidates of a Miller–Rabin run of `RP′` on the l-bit interval number `2 ^ (l - 1)`, so
the uniform l-bit sampler retains its nonzero denominator `2 ^ (l - 1)`. -/
theorem card_candidates_ofMillerRabin {k : ℕ} (ρ : RandomBitPrimeResidues k) (l : ℕ) (hl : 2 ≤ l)
    (accept : ℕ → Bool) (haccept : accept = millerRabinTest ρ)
    (hprime : ∀ n, accept n = true ↔ Nat.Prime n) :
    (ofCandidates l hl accept hprime).run.T.ncard = 2 ^ (l - 1) := sorry

end RandomBitPrime

namespace RPSetup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The execution measure of a §9.4.1 `Ch9.RPSetup` is a probability measure: the named projection
instance through which downstream bridge lemmas recover this fact by typeclass inference. -/
instance instProbability (S : RPSetup Ω) : IsProbabilityMeasure S.P := S.isProbabilityMeasure

end RPSetup

end Ch10

end
