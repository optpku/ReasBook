/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_4

/-!
# Proposition 8.1.4: probabilities of a union of two events

For two events `𝒜`, `ℬ` of a probability space, the source records three facts:

- (8.3) `P[𝒜 ∪ ℬ] ≤ P[𝒜] + P[ℬ]` (the union bound);
- (8.4) `P[𝒜 ∪ ℬ] = P[𝒜] + P[ℬ]` when `𝒜` and `ℬ` are disjoint (`𝒜 ∩ ℬ = ∅`);
- (8.5) the exact formula `P[𝒜 ∪ ℬ] = P[𝒜] + P[ℬ] - P[𝒜 ∩ ℬ]`.

As in Definition 8.1.4, an event is a subset `A : Set Ω` of the sample space and `P[E]` is the
real-valued probability `μ.real E` of a probability measure `μ : Measure Ω` carrying
`MeasureTheory.IsProbabilityMeasure μ`. All three facts are the real-valued union lemmas of
mathlib specialized to this reading; the labeled entries below are thin source-facing bridges,
with the canonical owners recorded in their docstrings.
-/

open MeasureTheory

@[expose] public section

namespace ProbabilityTheory

/-- Proposition 8.1.4 (1): for events `A` and `B` of a probability space `μ`,
`P[A ∪ B] ≤ P[A] + P[B]`, where `P[E] = μ.real E`. The canonical owner is
`MeasureTheory.measureReal_union_le`, which holds for any measure and needs no side conditions. -/
theorem prob_union_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A B : Event Ω) : μ.real (A ∪ B) ≤ μ.real A + μ.real B := sorry

/-- Proposition 8.1.4 (2): for disjoint events `A` and `B` of a probability space `μ`,
`P[A ∪ B] = P[A] + P[B]`, where `P[E] = μ.real E`. The side condition
`A ∩ B = ∅` is expressed as `Disjoint A B`, and `MeasurableSet A` is required, as in the
canonical owner `MeasureTheory.measureReal_union'`. -/
theorem prob_union_of_disjoint {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : Event Ω} (hAB : Disjoint A B) (hA : MeasurableSet A) :
    μ.real (A ∪ B) = μ.real A + μ.real B := sorry

/-- Proposition 8.1.4 (3): for measurable events `A` and `B` of a probability space `μ`,
`P[A ∪ B] = P[A] + P[B] - P[A ∩ B]`, where `P[E] = μ.real E`. The canonical owner is
`MeasureTheory.measureReal_union_add_inter`, which states
`μ.real (A ∪ B) + μ.real (A ∩ B) = μ.real A + μ.real B`. -/
theorem prob_union_eq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Event Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    μ.real (A ∪ B) = μ.real A + μ.real B - μ.real (A ∩ B) := sorry

end ProbabilityTheory

/-
Reuse block for Proposition 8.1.4: the canonical mathlib owners of the three facts above.
-/
#check @MeasureTheory.measureReal_union_le
#check @MeasureTheory.measureReal_union'
#check @MeasureTheory.measureReal_union_add_inter
