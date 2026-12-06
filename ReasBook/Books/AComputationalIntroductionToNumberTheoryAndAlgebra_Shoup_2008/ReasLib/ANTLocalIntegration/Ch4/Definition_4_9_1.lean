/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_9_1_Periodicity

/-!
# Definition 4.9.1 (source §4.6.3): ultimately periodic sequences

Source passage (Shoup, §4.6.3, the definition preceding Exercises 4.21–4.23):

> "For the following exercises, we need a definition. Let `Ψ = {z i}` (i = 1, 2, …) be a sequence
> of elements drawn from some arbitrary set. For integers `k ≥ 0` and `ℓ ≥ 1`, we say that `Ψ` is
> `(k, ℓ)`-periodic if `z i = z (i + ℓ)` for all `i > k`; in addition, we say that `Ψ` is
> *ultimately periodic* if it is `(k, ℓ)`-periodic for some `(k, ℓ)`."

## Translation

The reusable owner of this item is `Sequence.EventuallyPeriodic`
(`Ch4/Definition_4_9_1_Periodicity.lean`): a predicate on a sequence `f : ℕ → α`,
`∃ k ℓ, 0 < ℓ ∧ ∀ i, k < i → f (i + ℓ) = f i`, with data companions
`Sequence.EventuallyPeriodic.preperiod` / `.period` returning genuine `ℕ` witnesses and the spec
`Sequence.EventuallyPeriodic.period_spec` exposing the source's defining clause. This file keeps the
labeled source-facing entry as a thin bridge to that owner: `Definition_4_9_1.isPeriodicAt` states
the source's `(k, ℓ)`-periodic condition verbatim, with
`Definition_4_9_1.eventuallyPeriodic_iff_exists_isPeriodicAt` recovering the second clause. Statements
only; every proof body is `:= sorry`.
-/

public section

namespace Definition_4_9_1

universe u

/-- Definition 4.9.1: the source's `(k, ℓ)`-periodic condition. A sequence `f : ℕ → α` (the source's
`Ψ = {z i}`) is `(k, ℓ)`-periodic for a pre-period `k ≥ 0` and a period `ℓ ≥ 1` when `0 < ℓ` and
`f (i + ℓ) = f i` for all `i > k`. Keeping `0 < ℓ` as part of the predicate is what makes this the
source's condition, and `Sequence.EventuallyPeriodic f` is the statement that it holds for some pair
`(k, ℓ)`. -/
def isPeriodicAt {α : Type u} (f : ℕ → α) (k ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ i : ℕ, k < i → f (i + ℓ) = f i

/-- Unfolding of the `(k, ℓ)`-periodic condition: `isPeriodicAt f k ℓ` holds exactly when the period
is positive and `f (i + ℓ) = f i` for all `i > k`. This is the `↔` normal form of `isPeriodicAt`, for
`rw`/`unfold` use, and it exposes the two clauses of the source's definition separately. -/
theorem isPeriodicAt_iff {α : Type u} (f : ℕ → α) (k ℓ : ℕ) :
    isPeriodicAt f k ℓ ↔ 0 < ℓ ∧ ∀ i : ℕ, k < i → f (i + ℓ) = f i :=
  sorry

/-- Source bridge for ultimate periodicity: a sequence is ultimately periodic exactly when it is
`(k, ℓ)`-periodic for some pair `(k, ℓ)`, matching the source's second clause verbatim. -/
theorem eventuallyPeriodic_iff_exists_isPeriodicAt {α : Type u} (f : ℕ → α) :
    Sequence.EventuallyPeriodic f ↔ ∃ k : ℕ, ∃ ℓ : ℕ, isPeriodicAt f k ℓ :=
  sorry

end Definition_4_9_1

-- Canonical anchors for this item: the reusable owner of ultimate periodicity
-- and its companion API.
#check Sequence.EventuallyPeriodic
#check Sequence.EventuallyPeriodic.eq_iff
#check Sequence.EventuallyPeriodic.preperiod
#check Sequence.EventuallyPeriodic.period
#check Sequence.EventuallyPeriodic.period_spec
#check Sequence.EventuallyPeriodic.period_pos
#check Sequence.EventuallyPeriodic.purelyPeriodic
#check Sequence.EventuallyPeriodic.ofPeriodic
#check Sequence.EventuallyPeriodic.of_eventuallyConstant
#check Sequence.EventuallyPeriodic.map
#check Sequence.EventuallyPeriodic.tail_periodic_iff
#check Definition_4_9_1.isPeriodicAt
#check Definition_4_9_1.isPeriodicAt_iff
#check Definition_4_9_1.eventuallyPeriodic_iff_exists_isPeriodicAt

end
