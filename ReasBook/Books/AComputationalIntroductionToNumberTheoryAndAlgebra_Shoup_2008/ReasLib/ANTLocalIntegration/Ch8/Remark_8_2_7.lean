/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_2

/-!
# Remark 8.2.7: the names "law of total probability" and "Bayes' theorem"

Equations (8.9) and (8.10) are sometimes called the law of total probability, while (8.11) is
known as Bayes' theorem. Equation (8.10) is useful for computing or estimating `P[𝒜]`, and
(8.11) for computing or estimating `P[ℬ j | 𝒜]`, by conditioning on the events `ℬ i` of a finite
partition of the sample space.

The mathematical content lives in Propositions 8.2.1 and 8.2.2; this remark only names it and
describes its use. The canonical owners are
`probability_totalProbability` for (8.10) and
`ProbabilityTheory.cond_eq_sum_cond_mul_cond_of_biUnion_eq_univ` for (8.11), together with the
reusable finite-measure owner `ProbabilityTheory.prob_eq_sum_cond_mul_cond` and mathlib's
single-step Bayes identity `ProbabilityTheory.cond_eq_inv_mul_cond_mul`. The one formula of the
panel not yet stated on its own — (8.9), the partition expansion for an event when the `ℬ i` do
not themselves need nonzero probability — is recorded below as
`ProbabilityTheory.measure_eq_sum_cond_mul_cond_of_biUnion_eq_univ`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Remark 8.2.7 (1). Equation (8.9), the law of total probability for a finite partition: if
`{ℬ i}_{i ∈ s}` is a finite pairwise disjoint family of measurable events with
`⋃ i ∈ s, ℬ i = Set.univ`, then for every event `𝒜`

`μ 𝒜 = ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i)`.

Unlike (8.10), no `ℬ i` is required to have nonzero probability: a summand over an event of
measure zero vanishes. -/
theorem ProbabilityTheory.measure_eq_sum_cond_mul_cond_of_biUnion_eq_univ {ι : Type v}
    (𝒜 : Set Ω) (ℬ : ι → Set Ω) (s : Finset ι) (hmeas : ∀ i ∈ s, MeasurableSet (ℬ i))
    (hdisj : (s : Set ι).PairwiseDisjoint ℬ) (hU : ⋃ i ∈ s, ℬ i = Set.univ) :
    μ 𝒜 = ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i) := sorry

end

/-
Remark 8.2.7 (2). The formulas named in the remark are the established declarations below:
(8.10) is the law of total probability in its source-faithful partition form and in its
arbitrary-finite-measure form; (8.11) is Bayes' theorem in the same finite-partition setup; and
the single-step numerator identity of Bayes' theorem is mathlib's division-free form.
-/
#check @probability_totalProbability
#check @ProbabilityTheory.prob_eq_sum_cond_mul_cond
#check @ProbabilityTheory.cond_eq_sum_cond_mul_cond_of_biUnion_eq_univ
#check @ProbabilityTheory.cond_eq_inv_mul_cond_mul
#check @ProbabilityTheory.cond_mul_eq_inter
#check @ProbabilityTheory.cond_add_cond_compl_eq

end
