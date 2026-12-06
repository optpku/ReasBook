/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Periodic

/-!
# `Sequence.EventuallyPeriodic`: ultimately periodic sequences (Definition 4.9.1)

Shoup §4.6.3 (the definition preceding Exercises 4.21–4.23): a sequence
`Ψ = (z i)` indexed by `i = 1, 2, …` is `(k, ℓ)`-periodic, for integers `k ≥ 0` and `ℓ ≥ 1`, when
`z i = z (i + ℓ)` for all `i > k`; `Ψ` is ultimately periodic when it is `(k, ℓ)`-periodic for some
such pair `(k, ℓ)`.

## Translation

* the source index set `{1, 2, …}` is reindexed by `ℕ` through `i ↦ i - 1`, so the strict condition
  `i > k` becomes `k < i` and `k ≥ 0` is automatic;
* the codomain is an arbitrary type `α` (the source's "some arbitrary set");
* the equality `z i = z (i + ℓ)` is the one-sided `∀ i, k < i → f (i + ℓ) = f i` form of mathlib's
  `Function.Periodic`, restricted to the tail `{i | k < i}`;
* the period `ℓ*` and pre-period `k*` of `Exercise 4.21` are exposed as the plain `ℕ`-valued
  companions `Sequence.EventuallyPeriodic.period` and `Sequence.EventuallyPeriodic.preperiod`,
  which return a genuine witness of the predicate via `Classical.choose`. Their minimality and
  uniqueness (Exercise 4.21) is deliberately *not* part of this owner.

This is the item-owned foundation module: it owns the primitive predicate
`Sequence.EventuallyPeriodic` and its companion API, and is imported directly by
`Ch4.Definition_4_9_1` and by later §4.6.3 decimal-expansion items. Statements only; every proof
body is `:= sorry`, while the data-valued `period` / `preperiod` are real terms.
-/

public section

namespace Sequence

universe u v w

/-- Definition 4.9.1: a sequence `f : ℕ → α` is *ultimately periodic* if it is `(k, ℓ)`-periodic for
some pre-period `k` and positive period `ℓ`, i.e. `f (i + ℓ) = f i` for all `i > k`. This packages
the source's clause "`Ψ` is `(k, ℓ)`-periodic if `z i = z (i + ℓ)` for all `i > k`" together with
"ultimately periodic if it is `(k, ℓ)`-periodic for some `(k, ℓ)`". -/
def EventuallyPeriodic {α : Type u} (f : ℕ → α) : Prop :=
  ∃ k : ℕ, (∃ ℓ : ℕ, 0 < ℓ ∧ ∀ i : ℕ, k < i → f (i + ℓ) = f i)

/-- Definition 4.9.1 (unfolding spec): `EventuallyPeriodic f` holds exactly when `f` is
`(k, ℓ)`-periodic for some pre-period `k` and positive period `ℓ`. This is the `↔` normal form of
the owner, for `rw`/`unfold` use and to expose the source's existential `(k, ℓ)` clause. -/
theorem EventuallyPeriodic.eq_iff {α : Type u} (f : ℕ → α) :
    EventuallyPeriodic f ↔ ∃ k : ℕ, ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ i : ℕ, k < i → f (i + ℓ) = f i :=
  sorry

/-- Definition 4.9.1 (pre-period, data): a chosen pre-period `k` of an ultimately periodic sequence,
i.e. the witness returned by `Classical.choose`. This is the source's `k` of a `(k, ℓ)`-pair, and
`preperiod_spec` records that it satisfies the defining condition. -/
noncomputable def EventuallyPeriodic.preperiod {α : Type u} {f : ℕ → α}
    (h : EventuallyPeriodic f) : ℕ :=
  Classical.choose h

/-- Definition 4.9.1 (period, data): a chosen positive period `ℓ` of an ultimately periodic
sequence, i.e. the witness returned by `Classical.choose`. This is the source's `ℓ` of a
`(k, ℓ)`-pair, and `period_spec` records that it satisfies the defining condition. -/
noncomputable def EventuallyPeriodic.period {α : Type u} {f : ℕ → α}
    (h : EventuallyPeriodic f) : ℕ :=
  Classical.choose
    (Classical.choose_spec h :
      ∃ ℓ : ℕ, 0 < ℓ ∧ ∀ i : ℕ, h.preperiod < i → f (i + ℓ) = f i)

/-- Definition 4.9.1 (spec): for an ultimately periodic sequence `f`, the chosen data
`period h` and `preperiod h` satisfy the source's defining clause: `period h` is positive and
`f (i + period h) = f i` for all `i > preperiod h`. This exposes the full `(k, ℓ)`-periodic
condition of the source in one statement, so downstream items need not unfold the owner. -/
theorem EventuallyPeriodic.period_spec {α : Type u} {f : ℕ → α} (h : EventuallyPeriodic f) :
    0 < h.period ∧ ∀ i : ℕ, h.preperiod < i → f (i + h.period) = f i :=
  sorry

/-- Definition 4.9.1 (spec, positivity projection): the chosen period of an ultimately periodic
sequence is positive, matching the source's condition `ℓ ≥ 1`. -/
theorem EventuallyPeriodic.period_pos {α : Type u} {f : ℕ → α} (h : EventuallyPeriodic f) :
    0 < h.period :=
  sorry

/-- Definition 4.9.1 ("purely periodic", `k = 0`): a sequence is purely periodic when it is
`(0, ℓ)`-periodic with positive period `ℓ`, i.e. the sequence starting at index 1 is periodic with positive period.
This is the source's "If its pre-period is zero, then `Ψ` is called purely periodic", stated
through mathlib's canonical `Function.Periodic` owner. -/
def EventuallyPeriodic.purelyPeriodic {α : Type u} (f : ℕ → α) : Prop :=
  ∃ ℓ : ℕ, 0 < ℓ ∧ Function.Periodic (fun i : ℕ ↦ f (i + 1)) ℓ

/-- Definition 4.9.1 (constructor from `Function.Periodic`): a positive-period `Function.Periodic`
sequence is ultimately periodic, with pre-period `0`. This bridges the source's "purely periodic"
case to the owner. -/
theorem EventuallyPeriodic.ofPeriodic {α : Type u} {f : ℕ → α} {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hf : Function.Periodic f ℓ) : EventuallyPeriodic f :=
  sorry

/-- Definition 4.9.1 (canonical witness): an eventually constant sequence, `f i = f (k + 1)` for all
`i > k`, is ultimately periodic. This is the basic example of the source's notion and exercises the
owner with a concrete witness. -/
theorem EventuallyPeriodic.of_eventuallyConstant {α : Type u} {f : ℕ → α} (k : ℕ)
    (h : ∀ i : ℕ, k < i → f i = f (k + 1)) : EventuallyPeriodic f :=
  sorry

/-- Definition 4.9.1 (transport): ultimate periodicity is preserved by post-composition, i.e. if
`f` is ultimately periodic then so is `g ∘ f`. This supports digit maps and base conversions in the
later decimal-expansion items. -/
theorem EventuallyPeriodic.map {α : Type u} {β : Type v} {f : ℕ → α} (g : α → β)
    (h : EventuallyPeriodic f) : EventuallyPeriodic (g ∘ f) :=
  sorry

/-- Definition 4.9.1 (bridge to `Function.Periodic`): a sequence is `(k, ℓ)`-periodic exactly when
its tail `i ↦ f (i + (k + 1))` is `Function.Periodic` with period `ℓ`. This connects the source's
one-sided tail condition to mathlib's `Function.Periodic` API so the full `Periodic.*` lemma family
applies. -/
theorem EventuallyPeriodic.tail_periodic_iff {α : Type u} (f : ℕ → α) (k ℓ : ℕ) :
    (∀ i : ℕ, k < i → f (i + ℓ) = f i) ↔
      Function.Periodic (fun i : ℕ ↦ f (i + (k + 1))) ℓ :=
  sorry

end Sequence

end
