/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4_EventWiseIndependence
public import Mathlib.Probability.Independence.Basic

/-!
# Mutually independent families of events (Definition 8.2.6)

The family of events `{Aᵢ}ᵢ∈I` is called *mutually independent* when it is `k`-wise independent
for all positive integers `k`. Equivalently, mutual independence means
`μ (⋂ j ∈ J, A j) = ∏ j ∈ J, μ (A j)` for all `J ⊆ I`.

Mutual independence itself is reused verbatim from mathlib as `ProbabilityTheory.iIndepSet`; the
`k`-wise layer is the reusable predicate `ProbabilityTheory.eventKWiseIndep` owned by
`Ch8.Definition_8_2_4_EventWiseIndependence`. This file records those reuses and states the
source's two clauses as thin source-facing bridges.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- `Definition 8.2.6 (1)`. The family of events `{Aᵢ}ᵢ∈I` is mutually independent with respect
to `μ` if and only if it is `k`-wise independent for every positive integer `k`.

Mutual independence `iIndepSet A μ` is the canonical mathlib owner and `k`-wise independence is
the project predicate `eventKWiseIndep`; this bridge exposes the source's "for all `k`" clause. -/
theorem iIndepSet_iff_forall_eventKWiseIndep {A : ι → Set Ω} {μ : Measure Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    iIndepSet A μ ↔ ∀ k : ℕ, 0 < k → eventKWiseIndep A k μ :=
  sorry

/-- `Definition 8.2.6 (2)`. The family of events `{Aᵢ}ᵢ∈I` is mutually independent with respect
to `μ` if and only if the probability of the intersection of every subfamily indexed by a
`Finset` `J` factors as the product of the individual probabilities, i.e.
`μ (⋂ j ∈ J, A j) = ∏ j ∈ J, μ (A j)` for all `J`.

Mutual independence `iIndepSet A μ` is the canonical mathlib owner; this bridge exposes the
source's product form and carries the measurability side condition required by the canonical
API. -/
theorem iIndepSet_iff_forall_meas_biInter {A : ι → Set Ω} {μ : Measure Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    iIndepSet A μ ↔ ∀ J : Finset ι, μ (⋂ j ∈ J, A j) = ∏ j ∈ J, μ (A j) :=
  sorry

end ProbabilityTheory

section ReuseChecks

-- `Definition 8.2.6` (canonical reuse): mutual independence of an event family is owned by
-- mathlib's `ProbabilityTheory.iIndepSet`, with product and measurability companions
-- `iIndepSet_iff_meas_biInter`, `iIndepSet.meas_biInter`, and the set-of-sets route
-- `iIndepSets_singleton_iff`. The `k`-wise layer `eventKWiseIndep` and its spec/monotone
-- companions are owned by `Ch8.Definition_8_2_4_EventWiseIndependence`.
#check @ProbabilityTheory.iIndepSet
#check @ProbabilityTheory.iIndepSet_iff_meas_biInter
#check @ProbabilityTheory.iIndepSet.meas_biInter
#check @ProbabilityTheory.iIndepSets_singleton_iff
#check @ProbabilityTheory.eventKWiseIndep
#check @ProbabilityTheory.eventKWiseIndep_iff_forall_finset_card_le
#check @ProbabilityTheory.eventKWiseIndep_iff_forall_finset_card_eq
#check @ProbabilityTheory.eventKWiseIndep_mono

end ReuseChecks
