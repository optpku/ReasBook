/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1_TotalProbability

/-!
# Proposition 8.2.1: the law of total probability

If `{ℬ i}_{i ∈ I}` is a finite, pairwise disjoint family of events with union `Ω`, and each `ℬ i`
occurs with non-zero probability, then for any event `𝒜`

`P[𝒜] = ∑ i ∈ I, P[𝒜 | ℬ i] · P[ℬ i]`. (8.10)

The reusable owner of the identity is `ProbabilityTheory.prob_eq_sum_cond_mul_cond`, stated for an
arbitrary finite measure `μ`. The theorem below is the source-faithful shape of (8.10), with the
partition-of-`Ω` hypothesis `⋃ i ∈ s, ℬ i = Set.univ` and the nonvanishing hypothesis
`∀ i ∈ s, μ (ℬ i) ≠ 0` made explicit. The textbook's finite sample space with distribution `P` is
the special case of a probability measure on a finite `Ω`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Proposition 8.2.1 (equation (8.10)). Let `{ℬ i}_{i ∈ s}` be a finite pairwise disjoint family
of measurable events with `⋃ i ∈ s, ℬ i = Set.univ` and `μ (ℬ i) ≠ 0` for every `i ∈ s`. Then for
every event `𝒜` the law of total probability holds:

`μ 𝒜 = ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i)`.

Encoding the book's index set `I` as the `Finset` `s` and the event `𝒜` as a raw set, the term
`μ[𝒜 | ℬ i] * μ (ℬ i)` is `P[𝒜 | ℬ i] · P[ℬ i]`. -/
theorem probability_totalProbability {ι : Type v} (𝒜 : Set Ω) (ℬ : ι → Set Ω) (s : Finset ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (ℬ i)) (hdisj : (s : Set ι).PairwiseDisjoint ℬ)
    (hU : ⋃ i ∈ s, ℬ i = Set.univ) (hpos : ∀ i ∈ s, μ (ℬ i) ≠ 0) :
    μ 𝒜 = ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i) := sorry

/-
Label `Proposition 8.2.1` also relies on the following canonical mathlib declarations, recorded
here for reuse rather than re-declared:

* `ProbabilityTheory.cond_mul_eq_inter` — the per-summand identity `μ[𝒜 | ℬi] * μ ℬi = μ (ℬi ∩ 𝒜)`.
* `ProbabilityTheory.cond_add_cond_compl_eq` — the law of total probability for an event and its
  complement.
* `ProbabilityTheory.sum_meas_smul_cond_fiber` — the measure-valued fiber decomposition over a
  finitely valued random variable.
* `MeasureTheory.measure_biUnion_finset` — the measure of a finite disjoint union as its sum.
-/
#check ProbabilityTheory.cond_mul_eq_inter
#check ProbabilityTheory.cond_add_cond_compl_eq
#check ProbabilityTheory.sum_meas_smul_cond_fiber
#check MeasureTheory.measure_biUnion_finset

end
