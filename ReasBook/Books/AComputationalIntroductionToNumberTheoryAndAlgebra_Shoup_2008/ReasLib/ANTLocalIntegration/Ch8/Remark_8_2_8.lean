/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_6
public import Mathlib.Data.Fintype.Card

/-!
# Remark 8.2.8: mutual independence versus `n`-wise independence for events

For a finite family of events `{A_i}_{i ∈ I}` with `n := |I| > 0`, the source records that
mutual independence is equivalent to `n`-wise independence, and that for `0 < k ≤ n` the family
is `k`-wise independent exactly when every subfamily `{A_j}_{j ∈ J}` with `J ⊆ I` and `|J| = k`
is mutually independent.

Mutual independence is mathlib's `ProbabilityTheory.iIndepSet`; the `k`-wise layer is the
reusable predicate `ProbabilityTheory.eventKWiseIndep` of `Ch8.Definition_8_2_6`. The two source
clauses are stated below as atomic labeled theorems.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Remark 8.2.8 (1): if `n := |I| > 0`, then the finite family of events `{A_i}_{i ∈ I}` is
mutually independent if and only if it is `n`-wise independent. -/
theorem iIndepSet_iff_eventKWiseIndep_card {A : ι → Set Ω} {μ : Measure Ω}
    (hn : 0 < Fintype.card ι) :
    iIndepSet A μ ↔ eventKWiseIndep A (Fintype.card ι) μ := sorry

/-- Remark 8.2.8 (2): if `0 < k ≤ n` where `n := |I| > 0`, then `{A_i}_{i ∈ I}` is `k`-wise
independent if and only if `{A_j}_{j ∈ J}` is mutually independent for every `J ⊆ I` with
`|J| = k`, i.e. every `Finset` `J` with `J.card = k`. -/
theorem eventKWiseIndep_iff_forall_restrict_iIndepSet {A : ι → Set Ω} {μ : Measure Ω} {k : ℕ}
    (hk : 0 < k) (hk' : k ≤ Fintype.card ι) :
    eventKWiseIndep A k μ ↔ ∀ J : Finset ι, J.card = k → iIndepSet (J.restrict A) μ := sorry

end ProbabilityTheory

section ReuseChecks

-- Remark 8.2.8 canonical reuse: the mutual-independence owner is mathlib's
-- `ProbabilityTheory.iIndepSet`; the event `k`-wise layer `ProbabilityTheory.eventKWiseIndep`
-- and its spec/monotone companions are owned by `Ch8.Definition_8_2_6`, together with the
-- "for all `k`" counterpart `iIndepSet_iff_forall_eventKWiseIndep`.
#check @ProbabilityTheory.iIndepSet
#check @ProbabilityTheory.eventKWiseIndep
#check @ProbabilityTheory.iIndepSet_iff_forall_eventKWiseIndep
#check @ProbabilityTheory.eventKWiseIndep_iff_forall_finset_card_eq

end ReuseChecks
