/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1_TotalProbability

/-!
# Conditionalized law of total probability over a finite cover

For a finite pairwise disjoint measurable family `{𝒞 i}_{i ∈ s}` whose union contains an event
`ℬ` of nonzero measure, the conditional probability `μ[𝒜 | ℬ]` decomposes over the subfamily
`I* = {i ∈ s : μ (ℬ ∩ 𝒞 i) ≠ 0}` as

`μ[𝒜 | ℬ] = ∑ i ∈ s.filter (fun i ↦ μ (ℬ ∩ 𝒞 i) ≠ 0), μ[𝒜 | ℬ ∩ 𝒞 i] * μ[𝒞 i | ℬ]`.

This is the normalized (conditional) form of the law of total probability: it is the
denominator-cleared identity `μ (𝒜 ∩ ⋃ i ∈ s, 𝒞 i) = ∑ i ∈ s, μ[𝒜 | 𝒞 i] * μ (𝒞 i)`
(`ProbabilityTheory.prob_eq_sum_cond_mul_cond`) read under the conditioning measure `μ[|ℬ]`, with
`μ[|ℬ][|𝒞 i] = μ[|ℬ ∩ 𝒞 i]` (`ProbabilityTheory.cond_cond_eq_cond_inter`) and
`μ[𝒞 i | ℬ] = (μ[|ℬ]) (𝒞 i)`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

namespace ProbabilityTheory

/-- Exercise 8.2.3 (book Exercise 8.7). Let `ℬ` be a measurable event with `μ ℬ ≠ 0` and let
`{𝒞 i}_{i ∈ s}` be a finite pairwise disjoint family of measurable events whose union contains
`ℬ`. Then, for every measurable event `𝒜` and writing `I* = {i ∈ s : μ (ℬ ∩ 𝒞 i) ≠ 0}`,

`μ[𝒜 | ℬ] = ∑ i ∈ I*, μ[𝒜 | ℬ ∩ 𝒞 i] * μ[𝒞 i | ℬ]`. -/
theorem cond_eq_sum_cond_mul_cond_of_cover {𝒜 ℬ : Set Ω} {ι : Type v} {𝒞 : ι → Set Ω}
    (s : Finset ι) (h𝒜 : MeasurableSet 𝒜) (hℬ : μ ℬ ≠ 0) (hℬmeas : MeasurableSet ℬ)
    (hmeas : ∀ i ∈ s, MeasurableSet (𝒞 i)) (hdisj : (s : Set ι).PairwiseDisjoint 𝒞)
    (hcover : ℬ ⊆ ⋃ i ∈ s, 𝒞 i) :
    μ[𝒜 | ℬ] = ∑ i ∈ s.filter (fun i ↦ μ (ℬ ∩ 𝒞 i) ≠ 0),
      μ[𝒜 | ℬ ∩ 𝒞 i] * μ[𝒞 i | ℬ] := sorry

end ProbabilityTheory

end
