/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Halting with probability 1 for probabilistic algorithms (§9.2)

Remark 9.2.1 of the source announces the standing scope of the chapter: from this point on the
authors "shall mainly be interested in algorithms that halt with probability 1 on all inputs".
The source has just defined, for an algorithm `A` run on an input `x`, its halting probability
`α = ∑_{ω ∈ Ω} 2^{-|ω|}` over the exact execution paths, and for `α = 1` the associated
distribution `P` with `P ω = 2^{-|ω|}`; so "halts with probability 1 on input `x`" says that
the event of halting carries `P`-measure `1`.

This module owns that reusable notion at the level the rest of §9.1 uses it: an unbundled
`Prop`-valued predicate `HaltsWithProbabilityOne P halt` on an ambient measure `P` and the
halting event `halt` of one fixed execution, together with its "on all inputs" family form. The
canonical measure-theoretic content is supplied by mathlib's
`MeasureTheory.ae_iff_prob_eq_one` / `MeasureTheory.mem_ae_iff_prob_eq_one`, to which the
companion lemmas below are thin bridges; the predicate only fixes the domain wording "the
halting event has probability one", matching the project's existing idiom
`GenerateAndTest.haltsAlmostSurely` (`Ch9/Remark_9_4_2.lean`) for the §9.3 generate-and-test loop.
-/

open MeasureTheory

@[expose] public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

namespace ProbabilisticAlgorithm

/-- The source's "`A` halts with probability 1 on input `x`": the halting event `halt` of the
execution of `A` on `x` has probability one under the distribution `P` associated with `A` on
`x`, i.e. `P halt = 1`. Explicit in the ambient measure `P` and the halting event `halt`; the
"probability 1" content is exactly the measure of `halt`. -/
def HaltsWithProbabilityOne (P : Measure Ω) (halt : Set Ω) : Prop :=
  P halt = 1

/-- The source's "`A` halts with probability 1 on all inputs": for every input `x`, the halting
event `halt x` of the (possibly `x`-dependent) execution distribution `P x` carries probability
one. This is the family form of `HaltsWithProbabilityOne` over an explicit input type `X`, and
is the standing hypothesis under which the chapter's halting criteria are stated. -/
def HaltsWithProbabilityOneOnAllInputs {X : Type v} (P : X → Measure Ω) (halt : X → Set Ω) :
    Prop :=
  ∀ x, HaltsWithProbabilityOne (P x) (halt x)

/-- Bridge to the canonical mathlib interface: for a measurable halting event, halting with
probability 1 is the same as halting almost everywhere, `∀ᵐ ω ∂P, ω ∈ halt`, via
`MeasureTheory.ae_iff_prob_eq_one`. -/
theorem haltsWithProbabilityOne_iff_ae [IsProbabilityMeasure P] {halt : Set Ω}
    (hmeas : MeasurableSet halt) :
    HaltsWithProbabilityOne P halt ↔ ∀ᵐ ω ∂P, ω ∈ halt := by
  change P halt = 1 ↔ ∀ᵐ ω ∂P, ω ∈ halt
  rw [← MeasureTheory.mem_ae_iff_prob_eq_one hmeas]; exact MeasureTheory.mem_ae_iff

/-- Set-membership form of the bridge to the canonical mathlib interface: for a measurable
halting event, halting with probability 1 is the same as membership `halt ∈ ae P` almost
everywhere, via `MeasureTheory.mem_ae_iff_prob_eq_one`. -/
theorem haltsWithProbabilityOne_iff_mem_ae [IsProbabilityMeasure P] {halt : Set Ω}
    (hmeas : MeasurableSet halt) :
    HaltsWithProbabilityOne P halt ↔ halt ∈ MeasureTheory.ae P :=
  (MeasureTheory.mem_ae_iff_prob_eq_one hmeas).symm

/-- The "on all inputs" form unfolds pointwise: `A` halts with probability 1 on all inputs
exactly when each input's halting event has probability one under its execution distribution. -/
theorem haltsWithProbabilityOneOnAllInputs_iff {X : Type v} {P : X → Measure Ω}
    {halt : X → Set Ω} :
    HaltsWithProbabilityOneOnAllInputs P halt ↔ ∀ x, HaltsWithProbabilityOne (P x) (halt x) :=
  Iff.rfl

/-- Introduction rule: a halting event of `P`-measure one exhibits the source's property, so a
consumer who has proved `P halt = 1` obtains `HaltsWithProbabilityOne P halt` directly. -/
theorem haltsWithProbabilityOne_of_measure_one {P : Measure Ω} {halt : Set Ω}
    (h : P halt = 1) : HaltsWithProbabilityOne P halt :=
  h

/-- Elimination rule: a halting event known to have probability one can be handed to the
canonical measure-theory API as the almost-everywhere statement `∀ᵐ ω ∂P, ω ∈ halt`. -/
theorem ae_of_haltsWithProbabilityOne [IsProbabilityMeasure P] {halt : Set Ω}
    (h : HaltsWithProbabilityOne P halt) (hmeas : MeasurableSet halt) :
    ∀ᵐ ω ∂P, ω ∈ halt :=
  (haltsWithProbabilityOne_iff_ae hmeas).mp h

end ProbabilisticAlgorithm

end
