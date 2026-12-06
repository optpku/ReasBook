/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_6_RandomBitPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_13_PrimeInterval
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.UniformOn
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The conditional output law of Algorithm `RP′`

Source (Shoup, §10.3.3, Proposition 10.3.14, first clause): the first candidate `n` drawn by
`RP′` is uniform on the `ℓ`-bit interval `{2^(ℓ-1), …, 2^ℓ - 1}`, and the test `IsPrime` accepts
exactly the primes. Conditioning the output on the event that it is prime therefore leaves the
uniform candidate mass unchanged: every `ℓ`-bit prime is equally likely.

`RP′` restarts only while it rejects, so no prime is ever skipped and the conditional law of the
output on `{output is prime}` is the renormalization of the uniform law on the `ℓ`-bit primes.
The datum `RandomBitPrimeTrace` records the first candidate `firstCandidate`, the event
`KeyEvent = {output is prime}` together with its probability in closed form, and the output;
`cond_output_eq_uniformOn` identifies the conditional output law with the uniform law on the
`ℓ`-bit primes and `cond_output_eq_apply` gives the equal conditional point masses.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Ch10

/-- The mass of the renormalized uniform law on the `ℓ`-bit primes: `1 / (π(2^ℓ) − π(2^(ℓ-1)))`,
where `Ch10.twoPowPrimeCount ℓ` is the `ℓ`-bit prime count (positive for `ℓ ≥ 2`). -/
noncomputable def primeMass (l : ℕ) : ℝ≥0∞ :=
  ((twoPowPrimeCount l : ℝ≥0∞))⁻¹

/-- The uniform law on the `ℓ`-bit primes, renormalized from the uniform law on the whole `ℓ`-bit
candidate interval. The factor `2 ^ (ℓ - 1)` cancels the uniform candidate mass. -/
noncomputable def uniformOnPrimes (l : ℕ) : Measure ℕ :=
  (2 ^ (l - 1) : ℝ≥0∞) • (primeMass l • uniformOn (randomBitPrimeCandidates l))

/-- One probabilistic run of Algorithm `RP′` on input `ℓ ≥ 2` as seen by Proposition 10.3.14: the
first candidate `firstCandidate` drawn, being uniform on `{2^(ℓ-1), …, 2^ℓ - 1}`, the event
`KeyEvent` that the algorithm halts on a prime together with its probability `keyEventProb`, and
the output, which coincides with the accepted first candidate on that event. The law fields are
`Prop`-valued; the probability `keyEventProb` of halting on a prime is an explicit real datum. -/
structure RandomBitPrimeTrace (Ω : Type) [MeasurableSpace Ω] (l : ℕ) where
  /-- The source's input condition `2 ≤ l`. -/
  input_bound : 2 ≤ l
  /-- The execution probability measure of the run. -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The candidate `n` drawn in the first iteration of `RP′`. -/
  firstCandidate : Ω → ℕ
  /-- The first candidate is drawn uniformly from `{2^(l-1), …, 2^l - 1}`. -/
  firstCandidate_law : HasLaw firstCandidate (uniformOn (randomBitPrimeCandidates l)) P
  /-- The event that the output is prime: `RP′` halts on a prime. -/
  KeyEvent : Set Ω
  /-- The event that the algorithm halts on a prime is measurable. -/
  measurableSet_KeyEvent : MeasurableSet KeyEvent
  /-- The probability `P[output is prime]` of halting on a prime, as a real datum. -/
  keyEventProb : ℝ
  /-- The real datum `keyEventProb` is `P[output is prime]`. -/
  keyEventProb_spec : keyEventProb = (P KeyEvent).toReal
  /-- The output of the run. -/
  output : Ω → ℕ
  /-- On a halt the output is the accepted first candidate. -/
  output_eq_firstCandidate : ∀ ω ∈ KeyEvent, output ω = firstCandidate ω
  /-- A halt is exactly a prime output. -/
  keyEvent_iff_prime : ∀ ω, ω ∈ KeyEvent ↔ Nat.Prime (output ω)
  /-- On a halt the output lies in the `l`-bit candidate interval. -/
  output_mem_candidates : ∀ ω ∈ KeyEvent, output ω ∈ randomBitPrimeCandidates l
  /-- The source's first clause as a joint-law hypothesis: for every `l`-bit prime `p`, the run
  halts on `p` (output `p`) exactly when its first candidate is `p`. This is the output law of
  `RP′` that makes the conditional output law uniform on the `l`-bit primes. -/
  output_law : ∀ p ∈ randomBitPrimeCandidates l,
    P (KeyEvent ∩ firstCandidate ⁻¹' {p}) = P (output ⁻¹' {p} ∩ KeyEvent)

/-- The execution measure of a run trace of `RP′` is a probability measure. -/
instance RandomBitPrimeTrace.instProbability {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) : IsProbabilityMeasure T.P :=
  T.isProbabilityMeasure

/-- The source's event `{output is prime}` of Algorithm `RP′`, read off a run trace. -/
def RandomBitPrimeTrace.output_prime_event {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) : Set Ω :=
  {ω | Nat.Prime (T.output ω)}

/-- The event `{output is prime}` is the halting-on-a-prime event `KeyEvent` of the trace. -/
theorem RandomBitPrimeTrace.output_prime_event_eq {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) :
    RandomBitPrimeTrace.output_prime_event T = T.KeyEvent := sorry

/-- A run trace halts on a prime: the output of `RP′` is prime, i.e. it lies in the event
`KeyEvent`. -/
theorem RandomBitPrimeTrace.output_prime {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l)
    {ω : Ω} (h : ω ∈ T.KeyEvent) : Nat.Prime (T.output ω) :=
  (T.keyEvent_iff_prime ω).mp h

/-- A run trace outputs an `l`-bit integer: on a halt the output lies in
`{2^(l-1), …, 2^l - 1}`. -/
theorem RandomBitPrimeTrace.output_mem_bitCandidates {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) {ω : Ω} (h : ω ∈ T.KeyEvent) :
    T.output ω ∈ randomBitPrimeCandidates l :=
  T.output_mem_candidates ω h

/-- The source's event `{output is prime}` has positive probability: `RP′` halts on an `l`-bit
prime, and an `l`-bit prime exists for `l ≥ 2`. -/
theorem RandomBitPrimeTrace.output_prime_pos {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) : T.P T.output_prime_event ≠ 0 := sorry

/-- The spec form of the output law `RandomBitPrimeTrace.output_law`: for every `l`-bit prime `p`,
the run halts on the accepted first candidate, i.e. the joint mass of `{first candidate is p}`
with `KeyEvent` equals the joint mass of `{output is p}` with `KeyEvent`. -/
theorem RandomBitPrimeTrace.output_law_of_keyEvent {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) {p : ℕ} (hp : p ∈ randomBitPrimeCandidates l) :
    T.P (T.KeyEvent ∩ T.firstCandidate ⁻¹' {p}) = T.P (T.output ⁻¹' {p} ∩ T.KeyEvent) :=
  T.output_law p hp

/-- Bridge from the output law to the conditional output law of `RP′`: for every `p` in the `l`-bit
candidate interval, the conditional mass of `{output = p}` under the event `{output is prime}` is
the conditional mass of `{first candidate = p}`, i.e. the uniform candidate mass renormalized by
the halting probability. -/
theorem RandomBitPrimeTrace.cond_output_eq_uniformOn {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) {p : ℕ} (hp : p ∈ randomBitPrimeCandidates l) :
    T.P[T.firstCandidate ⁻¹' {p} | T.output_prime_event] =
      T.P[T.output ⁻¹' {p} | T.output_prime_event] :=
  sorry

/-- The joint numerator of the conditional output law of `RP′` on an `l`-bit prime `p`: it equals
the uniform candidate mass `1 / 2^(l-1)` times the halting probability `T.P KeyEvent`. Dividing by
this probability gives the renormalized per-prime mass `Ch10.primeMass l`. -/
theorem RandomBitPrimeTrace.cond_output_eq_primeMass {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) {p : ℕ} (hp : p ∈ randomBitPrimeCandidates l) :
    T.P[T.output ⁻¹' {p} | T.output_prime_event] * T.P T.output_prime_event =
      (2 ^ (l - 1) : ℝ≥0∞)⁻¹ * T.P T.output_prime_event :=
  sorry

/-- Equal conditional masses for two `l`-bit primes: on the event that the output of `RP′` is
prime, the `l`-bit primes `p` and `p'` receive the same mass. This is the reusable companion of
the labelled clause `Proposition 10.3.14 (1)`, which is owned by
`Ch10/Proposition_10_3_14.lean`. -/
theorem RandomBitPrimeTrace.cond_output_eq_apply {l : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (T : RandomBitPrimeTrace Ω l) {p p' : ℕ}
    (hp : p ∈ randomBitPrimeCandidates l) (hp' : p' ∈ randomBitPrimeCandidates l) :
    T.P[T.output ⁻¹' {p} | T.output_prime_event] =
      T.P[T.output ⁻¹' {p'} | T.output_prime_event] := sorry

end Ch10

end
