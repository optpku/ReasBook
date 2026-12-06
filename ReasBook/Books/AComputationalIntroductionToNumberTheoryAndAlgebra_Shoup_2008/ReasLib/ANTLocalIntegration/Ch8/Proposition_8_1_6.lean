/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_1_1

/-!
# Proposition 8.1.6: inclusion/exclusion grouped by cardinality

For a finite family of events `(A_i)_{i ∈ I}` in a probability space, the inclusion/exclusion
principle can be regrouped by the cardinality of the subfamily:

`P[⋃_{i∈I} A_i] = ∑_{k=1}^{|I|} (-1)^{k-1} ∑_{J ⊆ I, |J| = k} P[⋂_{j∈J} A_j]`.

Here `P[E] = p.toMeasure.real E` for a probability distribution `p`, and `J ⊆ I` ranges over the
finite subsets of `I` of size `k`, indexed by Mathlib's `Finset.powersetCard`. The `k = 1` term is
the sum of the individual probabilities, and the remaining terms group the nonempty subfamilies of
Theorem 8.1.1
(`ProbabilityTheory.inclusionExclusion`) by size. The intended proof of the regrouping steps uses
Mathlib's `Finset.sum_biUnion`/`Finset.sum_disjiUnion` over the `I.powersetCard k` blocks.
-/

open MeasureTheory
open scoped BigOperators

@[expose] public section

universe u v

namespace ProbabilityTheory

/-- Measure version of the grouped inclusion/exclusion identity: for a probability measure `μ`,
a finite family of measurable events `A` indexed by `I`, the real measure of the union is the sum
of the individual probabilities plus the alternating sum over `k = 2, …, |I|` of the real
probabilities of the intersections over all `k`-element subfamilies `J ⊆ I`. -/
theorem inclusionExclusionGrouped_measure {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (I : Finset ι) (A : ι → Set Ω)
    (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    μ.real (⋃ i ∈ I, A i) =
      ∑ i ∈ I, μ.real (A i) +
        ∑ k ∈ Finset.Icc 2 I.card,
          (-1 : ℝ) ^ (k - 1) * ∑ J ∈ I.powersetCard k, μ.real (⋂ j ∈ J, A j) := sorry

/-- Proposition 8.1.6. For a probability distribution `p : PMF Ω` and a finite family of
measurable events `A` indexed by `I`, with `P[E] = p.toMeasure.real E`,
`P[⋃_{i∈I} A_i] = ∑_{i∈I} P[A_i] + ∑_{k=2}^{|I|} (-1)^{k-1} ∑_{J ⊆ I, |J| = k} P[⋂_{j∈J} A_j]`,
where `J` ranges over the `k`-element subsets `I.powersetCard k` of `I` and `k = 2, …, |I|` is
written as `Finset.Icc 2 I.card`. -/
theorem inclusionExclusionGrouped {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) (I : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    p.toMeasure.real (⋃ i ∈ I, A i) =
      ∑ i ∈ I, p.toMeasure.real (A i) +
        ∑ k ∈ Finset.Icc 2 I.card,
          (-1 : ℝ) ^ (k - 1) * ∑ J ∈ I.powersetCard k, p.toMeasure.real (⋂ j ∈ J, A j) := sorry

/-- Whole-index-type specialization of the grouped inclusion/exclusion identity: for a finite
index type `ι` and a family of measurable events `A : ι → Set Ω` of a probability measure `μ`,
the real measure of the union is the sum of the individual probabilities plus the alternating sum
over `k = 2, …, |ι|` of the real probabilities of the intersections over all `k`-element subsets of
`Finset.univ`. -/
theorem inclusionExclusionGrouped_univ {ι : Type v} [Fintype ι] {Ω : Type u}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (A : ι → Set Ω)
    (hA : ∀ i, MeasurableSet (A i)) :
    μ.real (⋃ i, A i) =
      ∑ i, μ.real (A i) +
        ∑ k ∈ Finset.Icc 2 (Fintype.card ι),
          (-1 : ℝ) ^ (k - 1) *
            ∑ J ∈ (Finset.univ : Finset ι).powersetCard k, μ.real (⋂ j ∈ J, A j) := sorry

end ProbabilityTheory
