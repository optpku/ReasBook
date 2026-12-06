/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.HasLaw

/-!
# The conditional distribution as a probability distribution

For a probability mass function `P` on a finite sample space `ι` and an event `B` of nonzero
mass, the conditional law `P(· | B)` is again a probability distribution: it reassigns to each
outcome `ω` the mass `P(ω) / P[B]` when `ω ∈ B` and `0` otherwise, and it returns
`P[A | B] = P[A ∩ B] / P[B]` on any event `A`. Intuitively, having learned that `B` occurred and
nothing else, `P(· | B)` is the updated distribution reflecting that partial knowledge.

The ambient owner for conditioning is mathlib's measure-level `ProbabilityTheory.cond`
`μ[· | ·]`; the derived distribution is the `PMF`-level `ProbabilityTheory.PMF.condPMF`
`Measure.toPMF (P.toMeasure[|B])`, which is pinned to the measure-level owner by
`PMF.condPMF_toMeasure_cond`. The pointwise formulas `PMF.condPMF_apply_of_mem` and
`PMF.condPMF_apply_of_notMem` and the event formula `PMF.condPMF_event_prob` reproduce the
textbook presentation; being a probability distribution follows from `PMF.toMeasure`. The learning
interpretation — having learned that the event `B` occurred and nothing else, the updated
distribution is `P(· | B)` — is recorded eventwise by `PMF.condPMF_updatedLaw`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u

variable {ι : Type u} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]

namespace ProbabilityTheory

namespace PMF

/-- The conditional measure `P.toMeasure[|B]` underlying `PMF.condPMF`: mathlib's measure-level
conditional measure, recorded as explicit data so that the probability-measure fact used by
`PMF.condPMF` is stated once, through mathlib's
`ProbabilityTheory.cond_isProbabilityMeasure_of_finite`. The source side condition `P[B] ≠ 0` is
carried by `PMF.condPMF` as an explicit proof argument; the conditional measure itself, as for
`ProbabilityTheory.cond`, is defined independently of it. -/
noncomputable abbrev condMeasure (P : PMF ι) (B : Set ι) : Measure ι :=
  P.toMeasure[|B]


/-- Remark 8.2.2: the conditional distribution `P(· | B)` of a probability mass function `P` on a
finite sample space `ι` given an event `B` of nonzero mass, as a probability mass function on `ι`.
It is the law of mathlib's measure-level conditional measure `P.toMeasure[|B]`, transported back to
the `PMF` layer by `Measure.toPMF`; its meaning is fixed by `PMF.condPMF_toMeasure_cond`. The mass
of `B` being nonzero is the source's side condition `P[B] ≠ 0` and is needed for the transported
measure to be a probability measure. -/
noncomputable def condPMF (P : PMF ι) (B : Set ι) (hB : P.toMeasure B ≠ 0) : PMF ι :=
  @Measure.toPMF ι _ _ _ (condMeasure P B) (cond_isProbabilityMeasure_of_finite hB (measure_ne_top _ _))

/-- Characterization of `PMF.condPMF` at the measure level: the measure associated to the
conditional distribution `P(· | B)` is exactly mathlib's conditional measure `P.toMeasure[|B]`.
This is the canonical spec lemma identifying the derived law with `ProbabilityTheory.cond`. -/
theorem condPMF_toMeasure_cond (P : PMF ι) (B : Set ι) (hB : P.toMeasure B ≠ 0) :
    (condPMF P B hB).toMeasure = P.toMeasure[|B] := sorry

/-- On the learned event `B`, the conditional mass is `P(ω) / P[B]`; this is
`PMF.condPMF_apply_of_mem_of_nonzero` for the target's `PMF.condPMF` owner. -/
theorem condPMF_apply_of_mem (P : PMF ι) (B : Set ι)
    (hB : P.toMeasure B ≠ 0) {ω : ι} (hω : ω ∈ B) :
    condPMF P B hB ω = (P.toMeasure B)⁻¹ * P ω := sorry

/-- Off the learned event `B`, the conditional distribution assigns mass `0`; this is
`PMF.condPMF_apply_of_notMem_of_nonzero` for the target's `PMF.condPMF` owner. -/
theorem condPMF_apply_of_notMem (P : PMF ι) (B : Set ι)
    (hB : P.toMeasure B ≠ 0) {ω : ι} (hω : ω ∉ B) :
    condPMF P B hB ω = 0 := sorry

/-- Event-level form of the conditional distribution: for a measurable event `A`, the
conditional measure of `A` given `B` is mathlib's `P.toMeasure[A | B]`, whose `cond_apply` form
is `(P.toMeasure B)⁻¹ * P.toMeasure (B ∩ A)`. Since `P[B] ≠ 0`, this is the source's ratio
`P[A ∩ B] / P[B]` (the intersection `B ∩ A` is the source's `A ∩ B` up to commutativity). -/
theorem condPMF_event_prob (P : PMF ι) (B A : Set ι) (hA : MeasurableSet A)
    (hB : P.toMeasure B ≠ 0) :
    (condPMF P B hB).toMeasure A = (P.toMeasure B)⁻¹ * P.toMeasure (B ∩ A) := sorry

/-- Remark 8.2.2: the learning interpretation of the conditional distribution. Suppose the random
variable `X : Ω → ι` has law the probability mass function `q` under the probability measure `P`
on the sample space, and we learn that the event `B` (a measurable `ι`-event) occurred, with
`q[B] ≠ 0` and `P[X ⁻¹' B] ≠ 0`. Then after learning `B` and nothing else, `X` has the
conditional law `q(· | B)`: its law under the updated distribution is `P` conditioned on the
event `X ∈ B`, i.e. `P[|X ⁻¹' B]`. This records the source statement that, having learned `B`,
the new distribution `q(· | B)` assigns new probabilities reflecting that partial knowledge;
`hXq` formalizes that the prior law of `X` (as a measure on `ι`) is `q`. -/
theorem condPMF_updatedLaw {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ι} (hX : Measurable X)
    (q : PMF ι) (B : Set ι) (hB : q.toMeasure B ≠ 0) (hBm : MeasurableSet B)
    (P : Measure Ω) [IsProbabilityMeasure P] (hXq : P.map X = q.toMeasure)
    (hP : P (X ⁻¹' B) ≠ 0) :
    HasLaw X (condPMF q B hB).toMeasure (P[|X ⁻¹' B]) := sorry

/-- Eventwise form of `PMF.condPMF_updatedLaw`: after learning `B`, the updated probability of the
event `X ∈ A` is the prior probability of that event conditioned on `X ∈ B`, namely
`P[X ∈ A | X ∈ B] = P(X ∈ A ∩ B) / P(X ∈ B)`. -/
theorem condPMF_updatedLaw_apply {Ω : Type u} [MeasurableSpace Ω] {X : Ω → ι} (hX : Measurable X)
    (q : PMF ι) (B : Set ι) (hB : q.toMeasure B ≠ 0) (hBm : MeasurableSet B)
    (P : Measure Ω) [IsProbabilityMeasure P] (hXq : P.map X = q.toMeasure)
    (hP : P (X ⁻¹' B) ≠ 0) {A : Set ι} (hA : MeasurableSet A) :
    (condPMF q B hB).toMeasure A = (P[|X ⁻¹' B]) (X ⁻¹' A) := sorry

end PMF

end ProbabilityTheory

end

-- The canonical measure-level owner of conditional probability: `μ[|s]` is `μ` restricted to `s`
-- and rescaled by `(μ s)⁻¹`.
#check ProbabilityTheory.cond

-- The axiomatic event-level form of `ProbabilityTheory.cond`: `μ[t | s] = (μ s)⁻¹ * μ (s ∩ t)`
-- for measurable `s`; this is the identity behind `PMF.condPMF_event_prob`.
#check ProbabilityTheory.cond_apply
