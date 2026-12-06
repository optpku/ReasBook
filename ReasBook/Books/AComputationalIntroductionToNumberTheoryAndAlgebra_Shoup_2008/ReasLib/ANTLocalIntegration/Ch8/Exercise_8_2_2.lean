/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_2_2_Inter
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1_TotalProbability

/-!
# Exercise 8.2.2: total probability over a finite disjoint cover of an event

Let `ℬ` be an event and `{ℬi i}_{i ∈ s}` a finite, pairwise disjoint family of measurable events
whose union is `ℬ`. Generalizing the law of total probability (equations (8.9) and (8.10)), for
every event `𝒜` we have

`μ (𝒜 ∩ ℬ) = ∑ i ∈ s, μ (𝒜 ∩ ℬi i)`, (1)

and if `μ ℬ ≠ 0` and `s* = {i ∈ s : μ (ℬi i) ≠ 0}`, then

`μ[𝒜 | ℬ] * μ ℬ = ∑ i ∈ s*, μ[𝒜 | ℬi i] * μ (ℬi i)`. (2)

Also, if `μ[𝒜 | ℬi i] ≤ α` for every `i ∈ s*`, then `μ[𝒜 | ℬ] ≤ α`. (3)

The book's index set `I` is encoded as the `Finset` `s` and the events as raw sets; the term
`μ[𝒜 | ℬi i] * μ (ℬi i)` is `P[𝒜 | ℬi] · P[ℬi]`. The reusable owner of (1) is
`ProbabilityTheory.meas_inter_eq_sum_meas_inter` (`Ch8.Exercise_8_2_2_Inter`), and the scalar
identity underlying (2) is the local law of total probability
`ProbabilityTheory.prob_eq_sum_cond_mul_cond` (`Ch8.Proposition_8_2_1_TotalProbability`)
restricted to the sub-`Finset` `s*`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Exercise 8.2.2 (1). Let `{ℬi i}_{i ∈ s}` be a finite, pairwise disjoint family of measurable
events with `⋃ i ∈ s, ℬi i = ℬ`, where `ℬ` is an event. Then for every event `𝒜`,

`P[𝒜 ∩ ℬ] = ∑ i ∈ s, P[𝒜 ∩ ℬi i]`.

This is a source-facing bridge to the reusable owner
`ProbabilityTheory.meas_inter_eq_sum_meas_inter` (`Ch8.Exercise_8_2_2_Inter`); the measurability of
`ℬ` is recovered from the family and passed positionally to that owner. -/
theorem meas_inter_eq_sum_meas_inter_of_union {ι : Type v} (𝒜 ℬ : Set Ω)
    (ℬi : ι → Set Ω) (s : Finset ι) (hmeas : ∀ i ∈ s, MeasurableSet (ℬi i))
    (hdisj : (s : Set ι).PairwiseDisjoint ℬi) (hunion : ⋃ i ∈ s, ℬi i = ℬ) :
    μ (𝒜 ∩ ℬ) = ∑ i ∈ s, μ (𝒜 ∩ ℬi i) :=
  ProbabilityTheory.meas_inter_eq_sum_meas_inter 𝒜 ℬ ℬi s hmeas hdisj
    (MeasurableSet.biUnion s.countable_toSet fun i hi ↦ hmeas i hi) hunion

/-- Exercise 8.2.2 (2). Let `{ℬi i}_{i ∈ s}` be a finite, pairwise disjoint family of measurable
events with `⋃ i ∈ s, ℬi i = ℬ` and `μ ℬ ≠ 0`, and let `s* = {i ∈ s : μ (ℬi i) ≠ 0}`. Then for
every event `𝒜`,

`P[𝒜 | ℬ] · P[ℬ] = ∑ i ∈ s*, P[𝒜 | ℬi i] · P[ℬi i]`.

The sum is restricted to the sub-`Finset` `s.filter (fun i ↦ μ (ℬi i) ≠ 0)`, which is the source's
`I* = {i ∈ I : P[ℬi] ≠ 0}`; terms with vanishing conditioning mass are not genuine conditional
events. The identity is stated natively in `ℝ≥0∞`, matching the `ProbabilityTheory.cond` API. -/
theorem cond_mul_meas_eq_sum_cond_mul_meas_of_union {ι : Type v} (𝒜 ℬ : Set Ω)
    (ℬi : ι → Set Ω) (s : Finset ι) (hmeas : ∀ i ∈ s, MeasurableSet (ℬi i))
    (hdisj : (s : Set ι).PairwiseDisjoint ℬi) (hunion : ⋃ i ∈ s, ℬi i = ℬ) (hB : μ ℬ ≠ 0) :
    μ[𝒜 | ℬ] * μ ℬ
      = ∑ i ∈ s.filter (fun i ↦ μ (ℬi i) ≠ 0), μ[𝒜 | ℬi i] * μ (ℬi i) := sorry

/-- Exercise 8.2.2 (3). Let `{ℬi i}_{i ∈ s}` be a finite, pairwise disjoint family of measurable
events with `⋃ i ∈ s, ℬi i = ℬ` and `μ ℬ ≠ 0`, let `s* = {i ∈ s : μ (ℬi i) ≠ 0}`, and suppose
`μ[𝒜 | ℬi i] ≤ α` for every `i ∈ s*`. Then

`P[𝒜 | ℬ] ≤ α`.

This is the weighted-averaging domination consequence of the identity of (2). The source's real
bound `α` is specialized to `α : ℝ≥0∞` to match the `ProbabilityTheory.cond` API; the quantifier
`∀ i ∈ s, μ (ℬi i) ≠ 0 → …` is the source's `∀ i ∈ I*, …` unfolded through `Finset.mem_filter`. -/
theorem cond_le_of_cond_le_of_union {ι : Type v} (𝒜 ℬ : Set Ω) (ℬi : ι → Set Ω) (s : Finset ι)
    (α : ℝ≥0∞) (hmeas : ∀ i ∈ s, MeasurableSet (ℬi i))
    (hdisj : (s : Set ι).PairwiseDisjoint ℬi) (hunion : ⋃ i ∈ s, ℬi i = ℬ) (hB : μ ℬ ≠ 0)
    (hα : ∀ i ∈ s, μ (ℬi i) ≠ 0 → μ[𝒜 | ℬi i] ≤ α) :
    μ[𝒜 | ℬ] ≤ α := sorry

end

end
