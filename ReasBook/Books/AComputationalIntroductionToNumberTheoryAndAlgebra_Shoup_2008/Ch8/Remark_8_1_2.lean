/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Remark 8.1.2: events, sample space, and the distribution-relative nature of probability

An `event` is a subset `A` of the sample space `Ω`, and the probability of `A` is `P[A]`. While an
event is simply a subset, any discussion of its probability (or of other properties introduced
later) always takes place *relative to a particular probability distribution* `P`, which may be
implicit from context.

Mathlib already owns every layer this convention presupposes, so this remark is pure canonical
reuse: events are `Set Ω`, a probability distribution is a `MeasureTheory.Measure Ω` carrying the
class fact `MeasureTheory.IsProbabilityMeasure μ` (`μ univ = 1`), and the bundled owner of a
concrete distribution is `MeasureTheory.ProbabilityMeasure Ω`, whose coercion to `Measure Ω` is a
probability measure. The labeled main entry is therefore the canonical `#check` block below; no
new declaration, instance, or sibling foundation module is warranted.
-/

universe u

open MeasureTheory

/-
Remark 8.1.2. Mathlib's canonical owner of "probability distribution" is the predicate
`MeasureTheory.IsProbabilityMeasure μ` on a raw measure `μ` together with the bundled subtype
`MeasureTheory.ProbabilityMeasure Ω`. An event `A : Set Ω` is simply a subset of the sample space,
and its probability is the measure value `μ A`, evaluated relative to the particular distribution
`μ`; `MeasureTheory.Measure.real` gives its real-valued version, and
`MeasureTheory.Measure.isProbabilityMeasure_map` keeps the probability side condition when the
distribution is pushed forward (the distribution-reassignment used by the coin-toss relabelling of
Example 8.1.3). Thus "the probability of an event" is never intrinsic to the set `A` but is always
relative to a chosen distribution.
-/
#check @MeasureTheory.IsProbabilityMeasure
#check @MeasureTheory.isProbabilityMeasure_iff
#check @MeasureTheory.ProbabilityMeasure
#check @MeasureTheory.ProbabilityMeasure.instIsProbabilityMeasureToMeasure
#check @MeasureTheory.Measure.real
#check @MeasureTheory.Measure.isProbabilityMeasure_map
