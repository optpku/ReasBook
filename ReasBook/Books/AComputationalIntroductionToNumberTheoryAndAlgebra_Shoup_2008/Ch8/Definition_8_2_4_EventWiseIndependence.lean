/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# `k`-wise independence of a finite family of events

The reusable independence predicate of §8.2. For a family of events `A : ι → Set Ω` and a
natural number `k`, the family is `k`-wise independent with respect to `μ` when the probability
of the intersection of every subfamily indexed by a `Finset` `J` with `|J| ≤ k` factors as the
product of the individual probabilities, `μ (⋂ j ∈ J, A j) = ∏ j ∈ J, μ (A j)`.

This is exactly the source condition; mutual independence of the subfamily is mathlib's
`ProbabilityTheory.iIndepSet`, reused verbatim. Since later Chapter 8 items (Definitions 8.2.6,
Remarks 8.2.8/8.3.2) consume this predicate, it lives in its own directly importable module.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- A family of events `A : ι → Set Ω` is `k`-wise independent with respect to `μ` when every
subfamily indexed by a `Finset` `J` with `J.card ≤ k` is mutually independent, i.e. for every
`Finset` `J` of indices with `J.card ≤ k` the restricted family `J.restrict A` satisfies
`iIndepSet`. This is the source's `|J| ≤ k` product-factorization condition. -/
def eventKWiseIndep (A : ι → Set Ω) (k : ℕ) (μ : Measure Ω) : Prop :=
  ∀ J : Finset ι, J.card ≤ k → iIndepSet (J.restrict A) μ

/-- Spec/Unfolding form of `eventKWiseIndep`: `A` is `k`-wise independent with respect to `μ`
exactly when every `Finset` subfamily `J` with `J.card ≤ k` is mutually independent. -/
theorem eventKWiseIndep_iff_forall_finset_card_le {A : ι → Set Ω} {k : ℕ} {μ : Measure Ω} :
    eventKWiseIndep A k μ ↔ ∀ J : Finset ι, J.card ≤ k → iIndepSet (J.restrict A) μ :=
  Iff.rfl

/-- Monotonicity of `eventKWiseIndep`: a larger `k` gives a stronger condition, so `k`-wise
independence follows from `k'`-wise independence whenever `k ≤ k'`. -/
theorem eventKWiseIndep_mono {A : ι → Set Ω} {k k' : ℕ} {μ : Measure Ω}
    (h : eventKWiseIndep A k' μ) (hk : k ≤ k') : eventKWiseIndep A k μ :=
  sorry

/-- Compatibility form of `eventKWiseIndep`: when every `Finset` `J` with `J.card ≤ k` extends to
a `Finset` `J'` with `J'.card = k`, the source's `|J| ≤ k` condition is equivalent to requiring
mutual independence only on the `k`-element subfamilies. -/
theorem eventKWiseIndep_iff_forall_finset_card_eq {A : ι → Set Ω} {k : ℕ} {μ : Measure Ω}
    (h_ext : ∀ J : Finset ι, J.card ≤ k → ∃ J' : Finset ι, J ⊆ J' ∧ J'.card = k) :
    eventKWiseIndep A k μ ↔ ∀ J : Finset ι, J.card = k → iIndepSet (J.restrict A) μ :=
  sorry

end ProbabilityTheory
