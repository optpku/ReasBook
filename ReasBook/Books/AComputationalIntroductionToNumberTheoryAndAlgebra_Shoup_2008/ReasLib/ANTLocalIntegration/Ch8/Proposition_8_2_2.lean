/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_2_Partition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1_TotalProbability

/-!
# Proposition 8.2.2: Bayes' theorem

In the standing setup of Proposition 8.2.1 — `{ℬ i}_{i ∈ I}` a finite, pairwise disjoint family of
measurable events covering the sample space `Ω`, with `P[ℬ i] ≠ 0` for every `i` — assume in
addition that `P[𝒜] ≠ 0`. Then for each `j ∈ I`:

`P[ℬ j | 𝒜] = P[𝒜 ∩ ℬ j] / P[𝒜] = P[𝒜 | ℬ j] · P[ℬ j] / ∑ i ∈ I, P[𝒜 | ℬ i] · P[ℬ i]`. (8.11)

The two equality links of (8.11) are stated atomically below. The chained canonical form, with
numerator already rewritten as the reversed product, is
`ProbabilityTheory.cond_eq_sum_cond_mul_cond_of_biUnion_eq_univ` in
`Ch8.Proposition_8_2_2_Partition`. The finite sample space with distribution `P` is the special
case of a probability measure `μ` on a measurable space `Ω`, and the finite index set `I` is the
`Finset` `s`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ι : Type v}

/-- Proposition 8.2.2 (1). Under the Proposition 8.2.1 setup (`hmeas`, `hdisj`, `hU`, `hpos`) and
`μ 𝒜 ≠ 0`, for each `j ∈ s` the conditional probability of `ℬ j` given `𝒜` is the probability of
the intersection over `μ 𝒜`:

`μ[ℬ j | 𝒜] = μ (𝒜 ∩ ℬ j) / μ 𝒜`.

This is the first equality link of (8.11). -/
theorem probability_bayes_eq_inter_div {𝒜 : Set Ω} {ℬ : ι → Set Ω} (s : Finset ι) (j : ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (ℬ i)) (hdisj : (s : Set ι).PairwiseDisjoint ℬ)
    (hU : ⋃ i ∈ s, ℬ i = Set.univ) (hpos : ∀ i ∈ s, μ (ℬ i) ≠ 0) (hj : j ∈ s)
    (hA : μ 𝒜 ≠ 0) :
    μ[ℬ j | 𝒜] = μ (𝒜 ∩ ℬ j) / μ 𝒜 := sorry

/-- Proposition 8.2.2 (2). Under the Proposition 8.2.1 setup (`hmeas`, `hdisj`, `hU`, `hpos`) and
`μ 𝒜 ≠ 0`, for each `j ∈ s` the conditional probability of `ℬ j` given `𝒜` is the reversed
product over the total-probability denominator:

`μ[ℬ j | 𝒜] = μ[𝒜 | ℬ j] * μ (ℬ j) / ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i)`.

Here `hU` makes the denominator equal `μ 𝒜` by (8.10), and `hpos` ensures every conditioning
event `ℬ i` has nonzero measure. This is the second equality link of (8.11). -/
theorem probability_bayes_eq_sum_cond_mul_cond {𝒜 : Set Ω} {ℬ : ι → Set Ω} (s : Finset ι)
    (j : ι) (hmeas : ∀ i ∈ s, MeasurableSet (ℬ i))
    (hdisj : (s : Set ι).PairwiseDisjoint ℬ) (hU : ⋃ i ∈ s, ℬ i = Set.univ)
    (hpos : ∀ i ∈ s, μ (ℬ i) ≠ 0) (hj : j ∈ s) (hA : μ 𝒜 ≠ 0) :
    μ[ℬ j | 𝒜] = μ[𝒜 | ℬ j] * μ (ℬ j) / ∑ i ∈ s, μ[𝒜 | ℬ i] * μ (ℬ i) := sorry

/-
Label `Proposition 8.2.2` also relies on the following canonical mathlib declaration for the
single-step Bayes ratio, recorded here for reuse rather than re-declared:

* `ProbabilityTheory.cond_eq_inv_mul_cond_mul` — `μ[t | s] = (μ s)⁻¹ * μ[s | t] * μ t`, the
  division-free form of the ratio `P[ℬ j | 𝒜] = P[𝒜 | ℬ j] * P[ℬ j] / P[𝒜]`.
-/
#check ProbabilityTheory.cond_eq_inv_mul_cond_mul

end
