/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_1_1

/-!
# Proposition 8.1.5: inclusion/exclusion for three events

For three events `𝒜`, `ℬ`, `𝒞` of a probability space,

`P[𝒜 ∪ ℬ ∪ 𝒞] = P[𝒜] + P[ℬ] + P[𝒞] - P[𝒜 ∩ ℬ] - P[𝒜 ∩ 𝒞] - P[ℬ ∩ 𝒞] + P[𝒜 ∩ ℬ ∩ 𝒞]`,

i.e. the sum of the individual probabilities, minus the correction term given by the pairwise
intersections, plus back the triple intersection because the pairwise correction over-corrects.

This is the three-event case of the general principle `ProbabilityTheory.inclusionExclusion`
(Theorem 8.1.1), i.e. the specialization of that identity to the case index type `Fin 3`; the
general statement itself is not restated here. As in Remark 8.1.2, an event is a subset of the
sample space and `P[·]` is the real-valued probability `μ.real ·` of a probability measure `μ`.
-/

open MeasureTheory

@[expose] public section

namespace ProbabilityTheory

/-- Proposition 8.1.5. For three measurable events `A`, `B`, `C` of a probability space `μ`,
`P[A ∪ B ∪ C] = P[A] + P[B] + P[C] - P[A ∩ B] - P[A ∩ C] - P[B ∩ C] + P[A ∩ B ∩ C]`, where
`P[E] = μ.real E`.

Starting from the sum of the individual probabilities, one subtracts the "correction term" given
by the pairwise intersections; this over-corrects, so the probability of the triple intersection
is added back. The union `A ∪ B ∪ C` is read as `(𝒜 ∪ ℬ) ∪ 𝒞`. -/
theorem inclusionExclusion_three {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (A B C : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) :
    μ.real (A ∪ B ∪ C) =
      μ.real A + μ.real B + μ.real C
        - μ.real (A ∩ B) - μ.real (A ∩ C) - μ.real (B ∩ C)
        + μ.real (A ∩ B ∩ C) := sorry

end ProbabilityTheory
