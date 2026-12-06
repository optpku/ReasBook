/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Notation_10_5_1
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.MeasurableSpace.Basic

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal

/-!
# Per-input success laws of discrete logarithms (Shoup §11.3, Exercise 11.11)

The source's algorithm `A` is a probabilistic algorithm on the fixed instance `(p, q, γ)` whose
randomness is the choice of `α` together with the coins of `A`. This module owns the execution model
`Ch10.DiscreteLogSampler p q γ hγ`: a sample space `Ω` modelled as the product of an input sample
space `Ωα` and a coin sample space `Ωc`, the drawn input `draw : Ω → G`, the coin string
`coin : Ω → Ωc`, the output `out : Ω → ℤ` (an integer representative of `log_γ α` on success, an
arbitrary value on failure), the probability law `law` of the experiment (including the random
choice of `α`), the number of steps `time` of one execution, the source's success probability
`ε(p, q, γ)`, and the assumed expected-polynomial-time bound. The success event is that the output
represents the correct logarithm `log_γ α` of the drawn input, and
`Ch10.DiscreteLogSampler.successAt` is its per-input probability.

The structure is data in `Type` with `draw`, `coin`, `out`, `lawIn`, `lawCoin` and `time` as
explicit non-`Prop` fields and the source's laws as `Prop`-valued fields. The concrete construction
data `Ch10.DiscreteLogSampler.amplifiedTrial A` is the source's amplified random self-reduction of
Exercise 11.11: `A′` runs three independent shifted trials — each draws `α * γ ^ rᵢ` for an
independent uniform `rᵢ ∈ ℤ_q`, invokes `A`, and shifts the answer back by `rᵢ` — and succeeds as
soon as one trial returns `log_γ α`. The single trial `nextTrial` is the internal building block.
The runtime consequence is the separate bridge `builtFrom_runsInExpectedPolynomialTimeAt`, the
fixed-input conclusion is `successAt_amplified_ge`, and `successProb_def` identifies the source's
`ε(p, q, γ)` with the law-mass of the success event.

Statements only; `Prop`-valued fields and companion laws are `:= sorry`.
-/

@[expose] public section

namespace Ch10

variable {G : Type u} [Group G]

/-- An integer `a` is a representative of the discrete logarithm `log_γ α` when `γ ^ a = α`. -/
def IsDiscreteLogOf (γ : G) (α : G) (a : ℤ) : Prop :=
  γ ^ a = α

/-- An integer `a` represents `log_γ α` in `ℤ_q` when `a ≡ log_γ α (mod q)`. -/
def RepresentsLogZMod (γ : G) (q : ℕ) (hγ : orderOf γ ∣ q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (a : ℤ) : Prop :=
  (a : ZMod q) = logZMod γ q hγ α hα

/-- The source's probabilistic algorithm on the instance `(p, q, γ)`: the drawn input `draw`, the
coins `coin`, the output map `out`, the probability law `law`, the running time `time`, the source's
success probability `ε(p, q, γ)`, and the assumed expected-polynomial-time bound. -/
structure DiscreteLogSampler (q : ℕ) (γ : G) (hγ : orderOf γ ∣ q) where
  /-- The sample space of the random input `α ∈ G`. -/
  Ωα : Type u
  /-- The sample space of the random coins of the algorithm. -/
  Ωc : Type u
  /-- The measurable structure on the input sample space. -/
  [measurableSpaceΩα : MeasurableSpace Ωα]
  /-- The measurable structure on the coin sample space. -/
  [measurableSpaceΩc : MeasurableSpace Ωc]
  /-- The marginal law of the random input `α`: the source's uniform law on `G = ⟨γ⟩`. -/
  lawIn : Measure Ωα
  /-- The marginal law of the coins of the algorithm. -/
  lawCoin : Measure Ωc
  /-- The input law is a probability measure. -/
  probabilityIn : IsProbabilityMeasure lawIn
  /-- The coin law is a probability measure. -/
  probabilityCoin : IsProbabilityMeasure lawCoin
  /-- The drawn input `α ∈ G` as a function of the execution. -/
  draw : Ωα × Ωc → G
  /-- The coin string used by the algorithm. -/
  coin : Ωα × Ωc → Ωc
  /-- The output value of one execution: an integer representative of `log_γ α` on success. -/
  out : Ωα × Ωc → ℤ
  /-- The running time (step count) of one execution. -/
  time : Ωα × Ωc → ℕ
  /-- The source's size parameter of the instance (e.g. `log₂ p`), used in the time bound. -/
  sizeSq : ℕ
  /-- The given algorithm's concrete cost bound, used by the source's expected-time assumption. -/
  costGiven : ℕ
  /-- The source's probability `ε(p, q, γ)`: the probability of success, over the random choice of
  `α` and the random choices made during the execution of the algorithm. It is a hypothesis datum
  with the source's bounds; the companion `DiscreteLogSampler.successProb_def` identifies it with
  the law-mass of the success event when the drawn input has the uniform law on `⟨γ⟩` with an
  independent coin marginal, which is what the source's `ε(p, q, γ)` denotes. -/
  successProb : ℝ
  /-- The source's assumption `0 < ε(p, q, γ)`. -/
  successProb_pos : 0 < successProb
  /-- The source's assumption `ε(p, q, γ) ≤ 1`. -/
  successProb_le_one : successProb ≤ 1

attribute [instance] DiscreteLogSampler.measurableSpaceΩα DiscreteLogSampler.measurableSpaceΩc

namespace DiscreteLogSampler

variable {q : ℕ} {γ : G} {hγ : orderOf γ ∣ q}

/-- The execution sample space: random input together with random coins. -/
abbrev Ω (S : DiscreteLogSampler q γ hγ) : Type u := S.Ωα × S.Ωc

/-- The execution space `S.Ω = S.Ωα × S.Ωc` carries the product measurable structure. -/
instance instMeasurableSpaceΩ (S : DiscreteLogSampler q γ hγ) : MeasurableSpace S.Ω :=
  inferInstanceAs (MeasurableSpace (S.Ωα × S.Ωc))

/-- The probability law of an execution: the product of the random input law and the coin law. -/
noncomputable def law (S : DiscreteLogSampler q γ hγ) : Measure S.Ω :=
  by
  letI := S.measurableSpaceΩα
  letI := S.measurableSpaceΩc
  exact S.lawIn.prod S.lawCoin

/-- The law of the experiment is a probability measure. -/
instance instIsProbabilityMeasureLaw (S : DiscreteLogSampler q γ hγ) :
    IsProbabilityMeasure S.law :=
  haveI := S.probabilityIn
  haveI := S.probabilityCoin
  inferInstanceAs (IsProbabilityMeasure (S.lawIn.prod S.lawCoin))

/-- The source's success event: an execution `ω` of `A` succeeds when its drawn input
`α = draw ω` lies in `⟨γ⟩` and its output `out ω` represents the logarithm `log_γ α`. -/
def Succeeds (S : DiscreteLogSampler q γ hγ) : Set S.Ω :=
  {ω | ∃ h : S.draw ω ∈ Subgroup.zpowers γ, RepresentsLogZMod γ q hγ (S.draw ω) h (S.out ω)}

/-- The source's per-input success event: a run `ω` of `A` succeeds on the input `α` when it draws
`α` and outputs `log_γ α`. -/
def SucceedsOn (S : DiscreteLogSampler q γ hγ) (α : G) : Set S.Ω :=
  {ω | S.draw ω = α} ∩ S.Succeeds

/-- The source's per-input success probability: the `law`-mass of the runs of `A` that succeed on
the input `α`. -/
noncomputable def successAt (S : DiscreteLogSampler q γ hγ) (α : G) : ℝ :=
  (S.law (S.SucceedsOn α)).toReal

/-- The source's assumption "for randomly chosen `α ∈ G`, and over the random choices made during
the execution of `A`": the drawn input has the uniform law `μ` on `G = ⟨γ⟩` (the elements of
`Subgroup.zpowers γ`) and the coins have law `lawCoin`. -/
def HasUniformInputLaw (S : DiscreteLogSampler q γ hγ) [MeasurableSpace G] (μ : Measure G) :
    Prop :=
  HasLaw (fun ω : S.Ω ↦ S.draw ω) μ S.law ∧
    HasLaw (fun ω : S.Ω ↦ S.coin ω) S.lawCoin S.law

/-- The source's uniform law `α ← G` on the subgroup `G = ⟨γ⟩` of order `q`, as a measure on the
ambient group: the law of the canonical uniform distribution `PMF.uniformOfFintype (⟨γ⟩)` pushed
forward along the inclusion. -/
noncomputable def uniformLawOnZpowers {G : Type u} [Group G] (γ : G) [MeasurableSpace G]
    [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)] : Measure G :=
  ((PMF.uniformOfFintype (Subgroup.zpowers γ)).map
    (fun x : Subgroup.zpowers γ ↦ (x : G))).toMeasure

/-- Specification of the source's uniform law on `⟨γ⟩`:
`HasUniformInputLaw S (uniformLawOnZpowers γ)` unfolds to the drawn input `α` having that uniform
law and the coins having law `S.lawCoin` under `S.law`, i.e. the source's probability space for the
random choice of `α` and of the coins of `A`. -/
theorem uniformLawOnZpowers_spec (S : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)] :
    HasUniformInputLaw S (uniformLawOnZpowers γ) ↔
      HasLaw (fun ω : S.Ω ↦ S.draw ω) (uniformLawOnZpowers γ) S.law ∧
        HasLaw (fun ω : S.Ω ↦ S.coin ω) S.lawCoin S.law :=
  sorry

/-- `Ch10.DiscreteLogSampler.SucceedsOn S α` unfolds to the runs of `S` that draw `α` and
succeed. -/
theorem SucceedsOn_def (S : DiscreteLogSampler q γ hγ) (α : G) :
    S.SucceedsOn α = {ω : S.Ω | S.draw ω = α} ∩ S.Succeeds :=
  sorry

/-- `Ch10.DiscreteLogSampler.successAt` is the `law`-mass of the per-input success event. -/
theorem successAt_def (S : DiscreteLogSampler q γ hγ) (α : G) :
    S.successAt α = (S.law (S.SucceedsOn α)).toReal :=
  sorry

/-- The expected running time `E[time] = ∫⁻ ω, time ω ∂law` of one execution of `S`, as an
`ℝ≥0∞` integral so that an infinite expectation is allowed; this is the source's expected-time
notion, following `Ch9.ProbabilisticAlgorithm.Algorithm.expectedTime`. -/
noncomputable def expectedTime (S : DiscreteLogSampler q γ hγ) : ℝ≥0∞ :=
  ∫⁻ ω, (S.time ω : ℝ≥0∞) ∂S.law

/-- The source's algorithm runs in expected polynomial time: there are constants `a, b, c` with
`E[time] = ∫⁻ ω, time ω ∂law ≤ a * sizeSq ^ b + c`. This is the expected-time form of the
source's assumption, following `ProbabilisticAlgorithm.Algorithm.expectedTime`. -/
def RunsInExpectedPolynomialTime (S : DiscreteLogSampler q γ hγ) : Prop :=
  ∃ a b c : ℕ, S.expectedTime ≤ (a : ℝ≥0∞) * (S.sizeSq : ℝ≥0∞) ^ b + c

/-- Companion normal form of `Ch10.DiscreteLogSampler.RunsInExpectedPolynomialTime`. -/
theorem RunsInExpectedPolynomialTime_def (S : DiscreteLogSampler q γ hγ) :
    S.RunsInExpectedPolynomialTime ↔
      ∃ a b c : ℕ, S.expectedTime ≤ (a : ℝ≥0∞) * (S.sizeSq : ℝ≥0∞) ^ b + c :=
  sorry


/-- The source's random self-reduction shift: the input `α ∈ ⟨γ⟩` is replaced by
`α * γ ^ r` for the uniformly chosen `r ∈ ℤ_q`, so that a uniform `α` stays uniform; the parameter
`hγ : orderOf γ ∣ q` is part of the instance `(q, γ, hγ)` of the source's algorithm. -/
noncomputable def shiftInput (γ : G) (q : ℕ) (hγ : orderOf γ ∣ q) (r : ZMod q) (α : G) : G :=
  α * γ ^ r.val

/-- The source's logarithms add under the shift: `log_γ (α * γ ^ r) = log_γ α + r` in `ℤ_q`. -/
theorem logZMod_shiftInput (γ : G) (q : ℕ) (hγ : orderOf γ ∣ q) (r : ZMod q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (hα' : shiftInput γ q hγ r α ∈ Subgroup.zpowers γ) :
    logZMod γ q hγ (shiftInput γ q hγ r α) hα' = logZMod γ q hγ α hα + r :=
  sorry

/-- The source's shift-back transform `a ↦ r - a` on logarithms: if `a` represents the logarithm
of the shifted input `α * γ ^ r`, then `shiftBack r a = r - a` represents the logarithm of `α`. -/
def shiftBack (q : ℕ) (r : ZMod q) (a : ℤ) : ℤ := (r - (a : ZMod q)).val

/-- Specification of the shift-back transform: on the raw representative `a` of a logarithm of
`α * γ ^ r`, the returned integer represents `log_γ α` in `ℤ_q`. -/
theorem shiftBack_spec (γ : G) (q : ℕ) (hγ : orderOf γ ∣ q) (r : ZMod q) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) (a : ℤ)
    (hα' : shiftInput γ q hγ r α ∈ Subgroup.zpowers γ)
    (ha : RepresentsLogZMod γ q hγ (shiftInput γ q hγ r α) hα' a) :
    ((shiftBack q r a : ℤ) : ZMod q) = logZMod γ q hγ α hα :=
  sorry

/-- The shifted-input trial of the source's `A′`: the random input `α ∈ G` is shifted by a uniformly
chosen `r ∈ ℤ_q` and fed to `A`, and the output of `A` is shifted back by `r`. It is a sampler on
the same instance `(q, γ)` whose input sample space is `Ωα × ZMod q`, whose coin marginal is
`lawCoin`, and whose time is that of a single call of `A`. -/
noncomputable def shiftedTrialLaw (A : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (ZMod q)] (uniformAlpha : Measure A.Ωα)
    (huniform : IsProbabilityMeasure uniformAlpha) :
    DiscreteLogSampler q γ hγ where
  Ωα := A.Ωα × ZMod q
  Ωc := A.Ωc
  measurableSpaceΩα := inferInstanceAs (MeasurableSpace (A.Ωα × ZMod q))
  measurableSpaceΩc := A.measurableSpaceΩc
  lawIn := uniformAlpha.prod (PMF.uniformOfFintype (ZMod q)).toMeasure
  lawCoin := A.lawCoin
  probabilityIn :=
    MeasureTheory.Measure.prod.instIsProbabilityMeasure uniformAlpha
      (PMF.uniformOfFintype (ZMod q)).toMeasure
  probabilityCoin := A.probabilityCoin
  draw := fun ω ↦ shiftInput γ q hγ ω.1.2 (A.draw (ω.1.1, ω.2))
  coin := fun ω ↦ A.coin (ω.1.1, ω.2)
  out := fun ω ↦ shiftBack q ω.1.2 (A.out (ω.1.1, ω.2))
  time := fun ω ↦ A.time (ω.1.1, ω.2)
  sizeSq := A.sizeSq
  costGiven := A.costGiven
  successProb := A.successProb
  successProb_pos := A.successProb_pos
  successProb_le_one := A.successProb_le_one

/-- The shift-correct success event of a run of the constructed `A′`: the drawn input is the
shifted input `shiftInput γ q hγ r α` of an `A`-run `(α, c)` and the output is the shifted-back
logarithm `out r (a)` of the shifted input, i.e. the source's run of `A` on `α * γ ^ r` with the
answer shifted back. -/
def ShiftCorrect (S : DiscreteLogSampler q γ hγ) (ω : S.Ω) : Prop :=
  ∃ (x : G) (r : ZMod q) (c : ℤ), S.draw ω = shiftInput γ q hγ r x ∧ S.out ω = shiftBack q r c ∧
    ∃ h : shiftInput γ q hγ r x ∈ Subgroup.zpowers γ, RepresentsLogZMod γ q hγ
      (shiftInput γ q hγ r x) h c

/-- Specification of the shifted trial: `shiftedTrialLaw A uniformAlpha huniform` draws
`shiftInput γ q hγ r α` from `α` of `A` and the shift `r`, uses the coins of `A`, and outputs the
shifted-back result `shiftBack q r (A.out ...)`; its law is the product `uniformAlpha ⊗ r` with
`lawCoin`, so it is the source's run of `A` on a random instance. -/
theorem shiftedTrialLaw_spec (A : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (ZMod q)] (uniformAlpha : Measure A.Ωα)
    (huniform : IsProbabilityMeasure uniformAlpha) :
    ((shiftedTrialLaw A uniformAlpha huniform).draw :
        (A.Ωα × ZMod q) × A.Ωc → G) =
        (fun ω ↦ shiftInput γ q hγ ω.1.2 (A.draw (ω.1.1, ω.2))) ∧
      ((shiftedTrialLaw A uniformAlpha huniform).out :
        (A.Ωα × ZMod q) × A.Ωc → ℤ) =
        (fun ω ↦ shiftBack q ω.1.2 (A.out (ω.1.1, ω.2))) :=
  sorry

/-- The source's shift law used by the construction: on an execution of `shiftedTrialLaw` whose
`A`-component draws `α`, the drawn input of the shifted trial is exactly `α * γ ^ r` with `r` the
uniform shift coordinate, i.e. `α ↦ shiftInput γ q hγ r α` is the shifted-input map. -/
theorem shiftedTrialLaw_draw_eq (α : G) (r : ZMod q) :
    shiftInput γ q hγ r α = α * powZMod γ q hγ r :=
  sorry

/-- The survivor law of the source's repeated trials on a fixed `α`: the probability `(1 - ε) ^ 3`
that all three shifted trials fail, computed in `ℝ≥0∞` from `ε` and the trial count. -/
noncomputable def amplifiedFailure (ε : ℝ≥0∞) : ℝ≥0∞ := (1 - ε) ^ 3

/-- Specification of the survivor law: the trial count is `3` and the amplified failure mass is
`(1 - ε) ^ 3`. -/
theorem amplifiedFailure_spec (ε : ℝ≥0∞) :
    amplifiedFailure ε = (1 - ε) ^ 3 :=
  sorry

/-- The source's amplification arithmetic, explicit form: if `0.001 ≤ ε ≤ 1` and the amplified
success `1 - amplifiedFailure ε` expands as `0.999 + (1 - ε) ^ 2 ε + (1 - ε) ε ^ 2 + ε ^ 3 -
0.001 ^ 3`, then `0.999 ≤ 1 - amplifiedFailure ε`. The numerical comparison is supplied by the
proof stage. -/
theorem amplifiedFailure_le (ε : ℝ≥0∞) (hε : (0.001 : ℝ≥0∞) ≤ ε) (hε₁ : ε ≤ 1) :
    1 - amplifiedFailure ε = 0.999 + (1 - ε) ^ 2 * ε + (1 - ε) * ε ^ 2 + ε ^ 3 - 0.001 ^ 3 →
      (0.999 : ℝ≥0∞) ≤ 1 - amplifiedFailure ε :=
  sorry

/-- Internal single-trial building block of the source's amplified algorithm: it draws the shifted
input `α * γ ^ r` of `A`'s drawn input `α` with a uniform shift `r ∈ ℤ_q`, invokes `A` on it, and
outputs the shifted-back logarithm `r - a` (`shiftBack`). Its input sample space is
`A.Ωα × ZMod q` and its coin space is `A.Ωc × ZMod q`. This is one trial only; the source's
`A′` performs three such trials and is `amplifiedTrial`. -/
noncomputable def nextTrial (A : DiscreteLogSampler q γ hγ) [Fintype (ZMod q)] :
    DiscreteLogSampler q γ hγ where
  Ωα := A.Ωα × ZMod q
  Ωc := A.Ωc × ZMod q
  measurableSpaceΩα := inferInstanceAs (MeasurableSpace (A.Ωα × ZMod q))
  measurableSpaceΩc := inferInstanceAs (MeasurableSpace (A.Ωc × ZMod q))
  lawIn := by
    letI := A.measurableSpaceΩα
    exact A.lawIn.prod (PMF.uniformOfFintype (ZMod q)).toMeasure
  lawCoin := by
    letI := A.measurableSpaceΩc
    exact A.lawCoin.prod (PMF.uniformOfFintype (ZMod q)).toMeasure
  probabilityIn := by
    letI := A.measurableSpaceΩα
    haveI := A.probabilityIn
    exact MeasureTheory.Measure.prod.instIsProbabilityMeasure A.lawIn
      (PMF.uniformOfFintype (ZMod q)).toMeasure
  probabilityCoin := by
    letI := A.measurableSpaceΩc
    haveI := A.probabilityCoin
    exact MeasureTheory.Measure.prod.instIsProbabilityMeasure A.lawCoin
      (PMF.uniformOfFintype (ZMod q)).toMeasure
  draw := fun ω ↦ shiftInput γ q hγ ω.1.2 (A.draw (ω.1.1, ω.2.1))
  coin := fun ω ↦ (A.coin (ω.1.1, ω.2.1), ω.2.2)
  out := fun ω ↦ shiftBack q ω.1.2 (A.out (ω.1.1, ω.2.1))
  time := fun ω ↦ 1 + A.time (ω.1.1, ω.2.1)
  sizeSq := A.sizeSq
  costGiven := A.costGiven
  successProb := A.successProb
  successProb_pos := A.successProb_pos
  successProb_le_one := A.successProb_le_one

/-- The source's amplified algorithm `A′`, built from `A` by three independent shifted trials on a
fixed input `α ∈ ⟨γ⟩`: the input `α` is drawn uniformly from `⟨γ⟩` (independent of `A`'s draw), and
the coins are three independent copies of A's coins together with three independent uniform shifts
`r₁, r₂, r₃ ∈ ℤ_q`. The output is that of `A` on the shifted input `α * γ ^ rᵢ`, shifted back by
`rᵢ`, for the first trial `i` whose shifted-back value represents `log_γ α`; when all three trials
fail, the output falls back to the first trial. The runtime is the sum of the three trial costs and
`A`'s three execution times, together with the shift costs. `successProb` is `A`'s success
probability, the source's `ε(p, q, γ)`. -/
noncomputable def amplifiedTrial (A : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (ZMod q)] [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)] :
    DiscreteLogSampler q γ hγ where
  Ωα := G
  Ωc := (A.Ωα × A.Ωc) × (A.Ωα × A.Ωc) × (A.Ωα × A.Ωc) × (ZMod q × ZMod q × ZMod q)
  measurableSpaceΩα := inferInstanceAs (MeasurableSpace G)
  measurableSpaceΩc := by
    letI := A.measurableSpaceΩα
    letI := A.measurableSpaceΩc
    exact inferInstance
  lawIn := uniformLawOnZpowers γ
  lawCoin := by
    letI := A.measurableSpaceΩα
    letI := A.measurableSpaceΩc
    haveI : Nonempty (ZMod q) := ⟨(0 : ZMod q)⟩
    exact (A.law.prod (A.law.prod (A.law.prod
      ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
        ((PMF.uniformOfFintype (ZMod q)).toMeasure.prod
          (PMF.uniformOfFintype (ZMod q)).toMeasure)))))
  probabilityIn := by
    rw [uniformLawOnZpowers]
    exact PMF.toMeasure.isProbabilityMeasure
      (PMF.map (fun x : Subgroup.zpowers γ ↦ (x : G))
        (PMF.uniformOfFintype (Subgroup.zpowers γ)))
  probabilityCoin := by
    letI := A.measurableSpaceΩα
    letI := A.measurableSpaceΩc
    exact MeasureTheory.Measure.prod.instIsProbabilityMeasure _ _
  draw := fun ω ↦ ω.1
  coin := fun ω ↦ ω.2
  out := fun ω ↦
    let a := shiftBack q ω.2.2.2.2.1 (A.out ω.2.1)
    let b := shiftBack q ω.2.2.2.2.2.1 (A.out ω.2.2.1)
    let c := shiftBack q ω.2.2.2.2.2.2 (A.out ω.2.2.2.1)
    if h : ω.1 ∈ Subgroup.zpowers γ then
      if (a : ZMod q) = logZMod γ q hγ ω.1 h then a
        else if (b : ZMod q) = logZMod γ q hγ ω.1 h then b
        else if (c : ZMod q) = logZMod γ q hγ ω.1 h then c
        else a
    else a
  time := fun ω ↦
    3 * (1 + A.time (ω.2.1)) + 3 * (1 + A.time (ω.2.2.1)) + 3 * (1 + A.time (ω.2.2.2.1)) + 3
  sizeSq := A.sizeSq
  costGiven := A.costGiven
  successProb := A.successProb
  successProb_pos := A.successProb_pos
  successProb_le_one := A.successProb_le_one

/-- The source's transfer law for the amplified algorithm: for every fixed input `α ∈ ⟨γ⟩`, if
`A` succeeds with probability `ε = A.successProb` on a uniformly random input, then the amplified
three-trial algorithm `amplifiedTrial A` succeeds on `α` with probability at least
`1 - (1 - ε) ^ 3`, where `amplifiedFailure ε = (1 - ε) ^ 3` is the all-trials-fail mass. -/
theorem successAt_amplified (A : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (ZMod q)] [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)]
    (hA : A.HasUniformInputLaw (uniformLawOnZpowers γ)) (α : G)
    (hα : α ∈ Subgroup.zpowers γ) :
    (1 : ℝ) - (amplifiedFailure (A.successProb.toNNReal : ℝ≥0∞)).toReal ≤
      (amplifiedTrial A).successAt α :=
  sorry

/-- The source's `0.999` per-input conclusion: under `ε ≥ 0.001`, every `α ∈ ⟨γ⟩` is computed by
the amplified algorithm `amplifiedTrial A` with probability at least `0.999`. -/
theorem successAt_amplified_ge (A : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (ZMod q)] [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)]
    (hA : A.HasUniformInputLaw (uniformLawOnZpowers γ))
    (hε : (0.001 : ℝ) ≤ A.successProb) (α : G) (hα : α ∈ Subgroup.zpowers γ) :
    (0.999 : ℝ) ≤ (amplifiedTrial A).successAt α :=
  sorry

end DiscreteLogSampler

end Ch10

namespace Ch10.DiscreteLogSampler

variable {G : Type u} [Group G] {q : ℕ} {γ : G} {hγ : orderOf γ ∣ q}

/-- The source's per-input expected running time of `S` on the fixed input `α ∈ ⟨γ⟩`: the expected
number of steps of the runs that draw `α`, i.e. `∫⁻ ω in {ω | draw ω = α}, time ω ∂law`. An
infinite value is allowed, as for `expectedTime`. -/
noncomputable def expectedTimeAt (S : DiscreteLogSampler q γ hγ) (α : G) : ℝ≥0∞ :=
  ∫⁻ ω in {ω : S.Ω | S.draw ω = α}, (S.time ω : ℝ≥0∞) ∂S.law

/-- The source's assumption "`A` runs in expected polynomial time" on every input: for every
`α ∈ ⟨γ⟩` there are constants `a, b, c` with `expectedTimeAt S α ≤ a * φ α ^ b + c`, where
`φ α` is the size of the input `α` (for the source's algorithm, the common size `log₂ p` of the
instance, but the per-input formulation keeps the size function explicit). -/
def RunsInExpectedPolynomialTimeAt (S : DiscreteLogSampler q γ hγ) (φ : G → ℕ) : Prop :=
  ∀ α ∈ Subgroup.zpowers γ, ∃ a b c : ℕ,
    S.expectedTimeAt α ≤ (a : ℝ≥0∞) * (φ α : ℝ≥0∞) ^ b + c

/-- Companion normal form of `Ch10.DiscreteLogSampler.RunsInExpectedPolynomialTimeAt`. -/
theorem RunsInExpectedPolynomialTimeAt_def (S : DiscreteLogSampler q γ hγ) (φ : G → ℕ) :
    S.RunsInExpectedPolynomialTimeAt φ ↔
      ∀ α ∈ Subgroup.zpowers γ, ∃ a b c : ℕ,
        S.expectedTimeAt α ≤ (a : ℝ≥0∞) * (φ α : ℝ≥0∞) ^ b + c :=
  sorry

/-- The runtime bridge of the source's construction: if `A′` is the concrete amplified algorithm
`amplifiedTrial A`, then `A′` runs in expected polynomial time on every input as soon as `A` does. -/
theorem builtFrom_runsInExpectedPolynomialTimeAt (A' A : DiscreteLogSampler q γ hγ)
    [MeasurableSpace G] [Fintype (ZMod q)] [Fintype (Subgroup.zpowers γ)]
    [Nonempty (Subgroup.zpowers γ)] (φ : G → ℕ) (hbuild : A' = amplifiedTrial A)
    (htime : A.RunsInExpectedPolynomialTimeAt φ) :
    A'.RunsInExpectedPolynomialTimeAt φ :=
  sorry

/-- The per-input law of the runs that draw `α`. -/
noncomputable abbrev lawAt (S : DiscreteLogSampler q γ hγ) (α : G) : Measure S.Ω :=
  S.law.restrict {ω : S.Ω | S.draw ω = α}

/-- `Ch10.DiscreteLogSampler.lawAt S α` is the restriction of the execution law to the runs that
draw `α`. -/
theorem lawAt_def (S : DiscreteLogSampler q γ hγ) (α : G) :
    S.lawAt α = S.law.restrict {ω : S.Ω | S.draw ω = α} :=
  sorry

/-- The source's `ε(p, q, γ) = S.successProb` is the `law`-mass of the success event when the drawn
input has the uniform law on `⟨γ⟩` and the coins are independent of the input under `law`, i.e. the
probability of success over the random choice of `α ∈ G` and the coins of the algorithm. -/
theorem successProb_def (S : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)]
    (hS : S.HasUniformInputLaw (uniformLawOnZpowers γ)) :
    S.successProb = (S.law S.Succeeds).toReal :=
  sorry

/-- The source's `ε(p, q, γ)` is the average of the per-input success probabilities `successAt`
over the random input `α ∈ ⟨γ⟩`. -/
theorem successProb_eq_alphaAverage (S : DiscreteLogSampler q γ hγ) [MeasurableSpace G]
    [Fintype (Subgroup.zpowers γ)] [Nonempty (Subgroup.zpowers γ)] :
    S.successProb =
      (∑ α : Subgroup.zpowers γ, S.successAt (α : G)) / Fintype.card (Subgroup.zpowers γ) :=
  sorry

end DiscreteLogSampler

end Ch10
