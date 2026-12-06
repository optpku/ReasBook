/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4

/-!
# `Definition 8.2.5`: pairwise independent families of events

The family of events `{A i}_{i ∈ I}` is *pairwise independent* when it is `2`-wise independent,
i.e. when the probability of the intersection of every two of the events factors as the product
of the individual probabilities. The canonical owner `ProbabilityTheory.eventPairwiseIndep`,
defined by `∀ i j, i ≠ j → IndepSet (A i) (A j) μ`, already lives in the directly importable
module `Ch8.Definition_8_2_4`.

This file records the source's product phrasings of pairwise independence as a source-facing bridge
over that reused owner: the product form `μ (A i ∩ A j) = μ (A i) * μ (A j)` for distinct `i ≠ j`.
The source's `k = 2` reading is the bridge `ProbabilityTheory.eventPairwiseIndep_iff_eventKWiseIndep_two`
and the pointwise event-independence reading is the owner definition itself, both already owned by
`Ch8.Definition_8_2_4` and reused here rather than restated. The index type is an
arbitrary `ι`, matching the source's remark that the choice of the index set plays no real role;
no finiteness assumption is needed, since the pairwise clause is purely binary over distinct index
pairs. The product-form bridge carries the standard probability hypothesis
`IsZeroOrProbabilityMeasure μ`, as required by the two-event factorization
`ProbabilityTheory.indepSet_iff_measure_inter_eq_mul`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- `Definition 8.2.5`. The family of events `{A i}_{i ∈ I}` is pairwise independent with respect
to `μ` if and only if `μ (A i ∩ A j) = μ (A i) * μ (A j)` for all distinct `i ≠ j`, the source's
product form of pairwise independence. The owner predicate `eventPairwiseIndep` and the source's
`k = 2` reading `eventPairwiseIndep_iff_eventKWiseIndep_two` are reused from
`Ch8.Definition_8_2_4`. -/
theorem eventPairwiseIndep_iff_forall_measure_inter_eq_mul {A : ι → Set Ω} {μ : Measure Ω}
    (hA : ∀ i, MeasurableSet (A i)) [IsZeroOrProbabilityMeasure μ] :
    eventPairwiseIndep A μ ↔ ∀ i j : ι, i ≠ j → μ (A i ∩ A j) = μ (A i) * μ (A j) :=
  sorry

end ProbabilityTheory

section ReuseChecks

-- `Definition 8.2.5` (canonical reuse): the pointwise clause is the reused owner
-- `ProbabilityTheory.eventPairwiseIndep` and the two-event independence owner
-- `ProbabilityTheory.IndepSet` (mathlib), the `k`-wise layer is
-- `ProbabilityTheory.eventKWiseIndep`, the mutual-independence owner is
-- `ProbabilityTheory.iIndepSet`, the product-form step at the single-pair level is mathlib's
-- `ProbabilityTheory.indepSet_iff_measure_inter_eq_mul`, and the source's `k = 2` reading is the
-- bridge `eventPairwiseIndep_iff_eventKWiseIndep_two` owned by `Ch8.Definition_8_2_4`.
#check @ProbabilityTheory.eventPairwiseIndep
#check @ProbabilityTheory.eventKWiseIndep
#check @ProbabilityTheory.IndepSet
#check @ProbabilityTheory.iIndepSet
#check @ProbabilityTheory.eventPairwiseIndep_iff_eventKWiseIndep_two
#check @ProbabilityTheory.indepSet_iff_measure_inter_eq_mul

end ReuseChecks
