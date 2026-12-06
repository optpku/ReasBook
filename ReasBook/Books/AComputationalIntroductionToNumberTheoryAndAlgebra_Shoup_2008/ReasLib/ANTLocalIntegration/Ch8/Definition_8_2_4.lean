/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4_EventWiseIndependence

/-!
# `Definition 8.2.4`: `k`-wise independent families of events

A finite family of events `{A i}_{i ∈ I}` is *`k`-wise independent* when the probability of the
intersection of every subfamily `J ⊆ I` with `|J| ≤ k` factors as the product of the individual
probabilities, `μ (⋂ j ∈ J, A j) = ∏ j ∈ J, μ (A j)`. The `k = 2` case is called *pairwise
independent*.

The reusable owner `ProbabilityTheory.eventKWiseIndep` — defined by exactly this `|J| ≤ k`
product-factorization condition — and its spec/monotonicity companions live in the directly
importable module `Ch8.Definition_8_2_4_EventWiseIndependence`; mutual independence itself is
mathlib's `ProbabilityTheory.iIndepSet`. This file carries the source's `k = 2` pairwise clause
as a source-facing bridge to `eventKWiseIndep`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- `Definition 8.2.4`. A family of events `A : ι → Set Ω` is *pairwise independent* with respect
to `μ` when `A i` and `A j` are independent for every two distinct indices `i ≠ j`. -/
def eventPairwiseIndep (A : ι → Set Ω) (μ : Measure Ω) : Prop :=
  ∀ i j : ι, i ≠ j → IndepSet (A i) (A j) μ

/-- `Definition 8.2.4`. Pairwise independence of a family of events is equivalent to the source's
`k = 2` case of `k`-wise independence: `A` is pairwise independent with respect to `μ` exactly
when it is `2`-wise independent. -/
theorem eventPairwiseIndep_iff_eventKWiseIndep_two {A : ι → Set Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] :
    eventPairwiseIndep A μ ↔ eventKWiseIndep A 2 μ :=
  sorry

/-- The source's `k`-wise independence tests the probability of each intersection of at most
`k` of the events. On a finite discrete sample space every event is measurable. -/
theorem eventKWiseIndep_iff_intersection_factorization {A : ι → Set Ω} {μ : Measure Ω}
    (hA : ∀ i, MeasurableSet (A i)) (k : ℕ) :
    eventKWiseIndep A k μ ↔
      ∀ J : Finset ι, J.card ≤ k → μ (⋂ i ∈ J, A i) = ∏ i ∈ J, μ (A i) := by sorry

end ProbabilityTheory

section ReuseChecks

-- `Definition 8.2.4` (canonical reuse): the mutual-independence owner reused by the `k`-wise
-- predicate is mathlib's `ProbabilityTheory.iIndepSet`, with the two-event independence owner
-- `ProbabilityTheory.IndepSet`; the `k`-wise layer `ProbabilityTheory.eventKWiseIndep` and its
-- spec/monotonicity companions are owned by
-- `Ch8.Definition_8_2_4_EventWiseIndependence`.
#check @ProbabilityTheory.iIndepSet
#check @ProbabilityTheory.IndepSet
#check @ProbabilityTheory.eventKWiseIndep
#check @ProbabilityTheory.eventKWiseIndep_iff_forall_finset_card_le
#check @ProbabilityTheory.eventKWiseIndep_mono

end ReuseChecks
