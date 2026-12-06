/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1_TotalProbability

/-!
# Bayes' theorem for a finite partition

Let `{ℬ i}_{i ∈ s}` be a finite family of pairwise disjoint measurable events covering the sample
space, with `μ (ℬ i) ≠ 0` for every `i ∈ s`. For an event `𝒜` of nonzero measure and an index
`j ∈ s`, the conditional probability of `ℬ j` given `𝒜` is the reversed product over the
total-probability denominator:

`μ[ℬ j | 𝒜] = μ[𝒜 | ℬ j] * μ (ℬ j) / ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i)`.

The denominator identity is the project owner `ProbabilityTheory.prob_eq_sum_cond_mul_cond`
(the source's law of total probability, Proposition 8.2.1).
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type v}

namespace ProbabilityTheory

/-- Proposition 8.2.2. Assume `{ℬ i}_{i ∈ s}` is a finite pairwise disjoint family of measurable
events with `⋃ i ∈ s, ℬ i = Set.univ` and `μ (ℬ i) ≠ 0` for every `i ∈ s`. If `μ 𝒜 ≠ 0`, then for
each `j ∈ s` Bayes' formula holds:

`μ[ℬ j | 𝒜] = μ[𝒜 | ℬ j] * μ (ℬ j) / ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i)`.

The numerator is the intermediate term `μ (𝒜 ∩ ℬ j)` of (8.11), rewritten through
`μ[𝒜 | ℬ j] * μ (ℬ j) = μ (ℬ j ∩ 𝒜)` and commutativity of intersection; the denominator is the
law of total probability (8.10). -/
theorem cond_eq_sum_cond_mul_cond_of_biUnion_eq_univ {𝒜 : Set Ω} {ℬ : ι → Set Ω}
    (s : Finset ι) (j : ι) (hmeas : ∀ i ∈ s, MeasurableSet (ℬ i))
    (hdisj : (s : Set ι).PairwiseDisjoint ℬ) (hU : ⋃ i ∈ s, ℬ i = Set.univ)
    (hpos : ∀ i ∈ s, μ (ℬ i) ≠ 0) (hj : j ∈ s) (hA : μ 𝒜 ≠ 0) :
    μ[ℬ j | 𝒜] = μ[𝒜 | ℬ j] * μ (ℬ j) / ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i) := sorry

end ProbabilityTheory

end
