/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability

/-!
# Measure decomposition over a finite disjoint sub-event

Let `{ℬ i}_{i ∈ s}` be a finite family of pairwise disjoint measurable events in a measured space
`(Ω, μ)` and let `ℬ` be their union. Then for every event `𝒜` the measure of the intersection
`𝒜 ∩ ℬ` decomposes as the sum of the measures of the individual intersections `𝒜 ∩ ℬ i`:

`μ (𝒜 ∩ ℬ) = ∑ i ∈ s, μ (𝒜 ∩ ℬ i)`.

The reusable owner `ProbabilityTheory.meas_inter_eq_sum_meas_inter` is stated for an arbitrary
finite measure `μ` and needs neither a partition-of-`Ω` hypothesis nor nonvanishing conditions,
so later files can import it directly. It is the specialization of
`MeasureTheory.measure_biUnion_finset` to the shifted family `i ↦ 𝒜 ∩ ℬ i`; the source-facing
`Ch8.Exercise_8_2_2` consumes it as clause (1).
-/

open MeasureTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

namespace ProbabilityTheory

/-- Measure decomposition over a finite disjoint sub-event: for a `Finset`-indexed pairwise
disjoint measurable family `ℬ` with union `ℬ`, the measure of `𝒜 ∩ ℬ` is the sum of the measures
`μ (𝒜 ∩ ℬ i)` over `i ∈ s`. The event `ℬ` is assumed measurable; it is recovered from the
family as the default value of `hmeasB`. -/
theorem meas_inter_eq_sum_meas_inter {ι : Type v} (𝒜 ℬ : Set Ω) (ℬi : ι → Set Ω) (s : Finset ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (ℬi i)) (hdisj : (s : Set ι).PairwiseDisjoint ℬi)
    (hmeasB : MeasurableSet (⋃ i ∈ s, ℬi i) :=
      MeasurableSet.biUnion s.countable_toSet fun i hi => hmeas i hi)
    (hunion : ⋃ i ∈ s, ℬi i = ℬ) :
    μ (𝒜 ∩ ℬ) = ∑ i ∈ s, μ (𝒜 ∩ ℬi i) := sorry

end ProbabilityTheory

end
