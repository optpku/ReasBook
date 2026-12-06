/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_11_2_Mass
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Event probability as a measure and as a real number

For a probability mass function `p`, the event probability `Ch8.eventProbability p A` of an
arbitrary subset lies in `[0, 1]`, as in the source: `eventProbability p A ≤ 1`. Once a measurable
space is available it agrees with the measure `p.toMeasure A` of the event, and its real-valued
reading `(eventProbability p A).toReal` agrees with the real measure `p.toMeasure.real A`.
-/

public section

universe u

open scoped ENNReal

namespace Ch8

/-- The event probability is the measure of the event for the probability measure attached to `p`,
`eventProbability p A = p.toMeasure A`, for every subset `A`; no measurability of `A` is needed. -/
theorem eventProbability_eq_toMeasure {Ω : Type u} [MeasurableSpace Ω] (p : PMF Ω) (A : Set Ω) :
    eventProbability p A = p.toMeasure A := sorry

/-- The event probability of an arbitrary subset `A` lies in `[0, 1]`, as in the source:
`eventProbability p A ≤ 1`. No measurability of `A` is needed, only the normalization
`∑' ω, p ω = 1` of the distribution. -/
theorem eventProbability_le_one {Ω : Type u} (p : PMF Ω) (A : Set Ω) :
    eventProbability p A ≤ 1 := sorry

/-- The real-valued reading of the event probability is the real measure of the event,
`(eventProbability p A).toReal = p.toMeasure.real A`, for every subset `A`. -/
theorem eventProbability_toReal_eq_measureReal {Ω : Type u} [MeasurableSpace Ω] (p : PMF Ω)
    (A : Set Ω) : (eventProbability p A).toReal = p.toMeasure.real A := sorry

end Ch8

end
