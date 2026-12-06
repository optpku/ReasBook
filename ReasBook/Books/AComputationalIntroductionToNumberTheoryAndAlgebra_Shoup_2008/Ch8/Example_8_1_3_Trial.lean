/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Bernoulli

/-!
# Point masses of a Bernoulli trial

A *Bernoulli trial* is an experiment with only two possible outcomes, `success` and `failure`,
with success probability `p` and failure probability `q := 1 - p`. Mathlib's canonical owner is
`ProbabilityTheory.bernoulliMeasure x y p`, which places mass `p` at the success outcome `x` and
mass `σ p = 1 - p` at the failure outcome `y` for distinct outcomes `x ≠ y`.

Mathlib records the mass of `bernoulliMeasure x y p` only on arbitrary measurable sets
(`bernoulliMeasure_apply` and its `@[simp]` membership variants). This module provides the
separately reusable point-mass (singleton) values by outcome, which downstream Chapter 8
finite-distribution items import directly.
-/

universe u

open MeasureTheory

public section

namespace ProbabilityTheory

/-- The success outcome `x` of the Bernoulli trial `bernoulliMeasure x y p` carries mass `p`: the
measure of the singleton `{x}` is `p`, the probability of a success. -/
theorem bernoulliMeasure_singleton_success {X : Type u} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x y : X) (hxy : x ≠ y) (p : unitInterval) :
    bernoulliMeasure x y p {x} = (unitInterval.toNNReal p : ENNReal) := sorry

/-- The failure outcome `y` of the Bernoulli trial `bernoulliMeasure x y p` carries mass
`1 - p`: the measure of the singleton `{y}` is `σ p`, the probability of a failure
`q := 1 - p`. -/
theorem bernoulliMeasure_singleton_failure {X : Type u} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x y : X) (hxy : x ≠ y) (p : unitInterval) :
    bernoulliMeasure x y p {y} = (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) := sorry

end ProbabilityTheory
