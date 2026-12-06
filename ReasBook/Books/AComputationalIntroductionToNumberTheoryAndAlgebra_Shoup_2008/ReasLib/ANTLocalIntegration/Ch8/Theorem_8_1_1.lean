/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Theorem 8.1.1: the inclusion/exclusion principle

For a finite family of events `(A_i)_{i ∈ I}` in a measurable space `Ω` with probability
distribution `P : PMF Ω`, the probability of the union is the alternating sum of the
probabilities of the intersections over all nonempty subfamilies:

`P[⋃_{i∈I} A_i] = ∑_{∅ ⊊ J ⊆ I} (-1)^{|J|-1} P[⋂_{j∈J} A_j]`.

Mathlib owns the canonical measure-theoretic statement
`MeasureTheory.measureReal_biUnion_eq_sum_powerset`; the labeled bridge below instantiates it for
the project's probability owner `PMF Ω`, using `p.toMeasure.real` as the real-valued probability
`P[·]`, and states the sum over nonempty subsets `J ⊆ I` as a sum over `I.powerset`.
-/

open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

/-- Theorem 8.1.1 (Inclusion/exclusion principle). Let `{A_i}_{i ∈ I}` be a finite family of
events in the measurable space `Ω`, with probabilities given by `p : PMF Ω`. Then
`P[⋃_{i∈I} A_i] = ∑_{∅ ⊊ J ⊆ I} (-1)^{|J|-1} P[⋂_{j∈J} A_j]`, the sum being over all nonempty
subsets `J` of `I`.

Here `P[E]` is the real-valued probability `p.toMeasure.real E`, and each event of the family is
required to be measurable, with respect to the ambient measurable space structure of `Ω`. The
exponent `|J| - 1` is the source's real-number exponent, read on the natural-number cardinal
`J.card - 1` since `J` is nonempty. -/
theorem inclusionExclusion {ι : Type v} {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) (I : Finset ι) (A : ι → Set Ω) (hA : ∀ i ∈ I, MeasurableSet (A i)) :
    p.toMeasure.real (⋃ i ∈ I, A i) =
      ∑ J ∈ I.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card - 1 : ℕ) * p.toMeasure.real (⋂ j ∈ J, A j) := by
          rw [MeasureTheory.measureReal_biUnion_eq_sum_powerset hA (fun i _ => MeasureTheory.measure_ne_top _ _)]
          apply Finset.sum_congr rfl
          intro J hJ
          have hpos := Finset.card_pos.mpr (Finset.mem_filter.mp hJ).2
          have he : J.card + 1 = J.card - 1 + 2 := by omega
          rw [he, pow_add]
          norm_num

/-- Specialization of the inclusion/exclusion principle to a whole finite index type `ι`
(in the measurable space `Ω`):
the probability of `⋃_{i} A_i` is the alternating sum of the probabilities of the intersections
over all nonempty subfamilies of `ι`. -/
theorem inclusionExclusion_univ {ι : Type v} [Fintype ι] {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) (A : ι → Set Ω) (hA : ∀ i, MeasurableSet (A i)) :
    p.toMeasure.real (⋃ i, A i) =
      ∑ J ∈ (Finset.univ : Finset ι).powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (J.card - 1 : ℕ) * p.toMeasure.real (⋂ j ∈ J, A j) := by
          simpa using inclusionExclusion p Finset.univ A (fun i _ => hA i)

end ProbabilityTheory
