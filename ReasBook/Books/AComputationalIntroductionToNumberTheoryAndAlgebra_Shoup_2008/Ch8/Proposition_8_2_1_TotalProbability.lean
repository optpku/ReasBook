/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability

/-!
# Law of total probability for a finite partition

Let `{ℬ i}_{i ∈ s}` be a finite family of pairwise disjoint measurable events in a measured space
`(Ω, μ, 𝒜)` and let `𝒜` be any event. Then the measure of `𝒜` restricted to the union of the
family decomposes as a sum of conditional probabilities:

`μ (𝒜 ∩ ⋃ i ∈ s, ℬ i) = ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i)`.

The conditioning measures `μ[· | ·]` are mathlib's `ProbabilityTheory.cond`. The scalar owner is
stated for an arbitrary finite measure `μ` and needs no partition-of-`Ω` hypothesis; the
`⋃ i ∈ s, ℬ i = Set.univ` specialization is the source's equation (8.10) in
`Ch8.Proposition_8_2_1`. The per-summand bridge `cond_mul_meas_eq_meas_inter` exposes each
summand as the intersection probability `μ (ℬ i ∩ 𝒜)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

namespace ProbabilityTheory

/-- Law of total probability for a finite disjoint family: for a `Finset`-indexed pairwise
disjoint measurable family `ℬ` and any event `𝒜`, the measure of `𝒜 ∩ ⋃ i ∈ s, ℬ i` equals the
sum of the conditional probabilities `μ[𝒜 | ℬ i] * μ (ℬ i)`. -/
theorem prob_eq_sum_cond_mul_cond {ι : Type v} (𝒜 : Set Ω) (ℬ : ι → Set Ω) (s : Finset ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (ℬ i)) (hdisj : (s : Set ι).PairwiseDisjoint ℬ) :
    μ (𝒜 ∩ ⋃ i ∈ s, ℬ i) = ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i) := sorry

/-- For an event `ℬi` of nonzero measure the summand `μ[𝒜 | ℬi] * μ ℬi` of the law of total
probability is the probability of the intersection, stated as mathlib's `cond_mul_eq_inter`. -/
theorem cond_mul_meas_eq_meas_inter {𝒜 ℬi : Set Ω} (hℬ : MeasurableSet ℬi) :
    μ[𝒜 | ℬi] * μ ℬi = μ (ℬi ∩ 𝒜) := sorry

end ProbabilityTheory

end
