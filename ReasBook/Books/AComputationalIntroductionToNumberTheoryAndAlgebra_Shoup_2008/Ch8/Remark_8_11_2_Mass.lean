/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Probability of an arbitrary event in a discrete distribution

For a probability mass function `p : PMF Ω` and an arbitrary subset `A ⊆ Ω`, the probability of
the event `A` is the sum of the masses of its elements. This owner is total on all subsets, needs
no measurable space, and records the sum in `ℝ≥0∞`, so infinite events are covered by the same
formula. The companion lemmas give the series reading, the finite-event formula, finiteness, and
invariance under reindexing along a bijection.
-/

public section

universe u v

open scoped ENNReal

namespace Ch8

/-- For a probability mass function `p` on the sample space `Ω`, `eventProbability p A` is the
probability of the event `A`: the sum `∑' ω, A.indicator p ω` of the probabilities of the elements
of the arbitrary subset `A ⊆ Ω`, as an infinite series when `A` is infinite. -/
noncomputable def eventProbability {Ω : Type u} (p : PMF Ω) (A : Set Ω) : ℝ≥0∞ :=
  p.toOuterMeasure A

/-- The event probability agrees with the outer measure of the event,
`eventProbability p A = p.toOuterMeasure A`. -/
theorem eventProbability_eq_def {Ω : Type u} (p : PMF Ω) (A : Set Ω) :
    eventProbability p A = p.toOuterMeasure A := sorry

/-- The probability of an event is the sum of the probabilities of its elements,
`eventProbability p A = ∑' ω, A.indicator p ω`. -/
theorem eventProbability_eq_tsum {Ω : Type u} (p : PMF Ω) (A : Set Ω) :
    eventProbability p A = ∑' ω, A.indicator p ω := sorry

/-- For a finite event, the probability is the finite sum of the probabilities of its elements,
`eventProbability p ↑s = ∑ ω ∈ s, p ω`. -/
theorem eventProbability_finite_sum {Ω : Type u} (p : PMF Ω) (s : Finset Ω) :
    eventProbability p ↑s = ∑ ω ∈ s, p ω := sorry

/-- The series defining the probability of an event converges: the probability
`eventProbability p A` of any event `A` is finite, `eventProbability p A ≠ ∞`. -/
theorem eventProbability_ne_top {Ω : Type u} (p : PMF Ω) (A : Set Ω) :
    eventProbability p A ≠ ∞ := sorry

/-- The event probability does not depend on the enumeration of the sample space: for any bijection
`f : ι → Ω`, `eventProbability p A = ∑' i, A.indicator p (f i)`. -/
theorem eventProbability_eq_tsum_comp {Ω : Type u} {ι : Type v} (p : PMF Ω) (A : Set Ω)
    (f : ι → Ω) (hf : Function.Bijective f) :
    eventProbability p A = ∑' i, A.indicator p (f i) := sorry

end Ch8

end
