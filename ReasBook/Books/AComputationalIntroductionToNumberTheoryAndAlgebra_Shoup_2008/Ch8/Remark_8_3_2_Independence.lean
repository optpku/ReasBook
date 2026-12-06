/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.Fintype.Card

/-!
# k-wise independence of a finite family of random variables

The reusable independence predicate of §8.3. A finite family `f` of random variables is
`k`-wise independent when every subfamily indexed by a `k`-element `Finset` is mutually
independent in the sense of mathlib's `ProbabilityTheory.iIndepFun`.

Mutual independence is reused verbatim from mathlib; only the `k`-wise layer is new here, since
it constrains the family by "every subfamily of at most `k` elements is mutually independent". This
predicate is the owner used by later Chapter 8 independence items, so it lives in its own
directly importable module.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type*} {ι : Type*} {β : ι → Type*}
  [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)]

/-- A finite family `f : ∀ i, Ω → β i` of random variables is `k`-wise independent with respect
to `μ` if every subfamily of at most `k` elements is mutually independent, i.e. for every `Finset` `J` of
indices with `J.card ≤ k`, the restricted family `J.restrict f` satisfies `iIndepFun`. -/
def kWiseIndep (f : ∀ i, Ω → β i) (k : ℕ) (μ : Measure Ω) : Prop :=
  ∀ J : Finset ι, J.card ≤ k → iIndepFun (J.restrict f) μ

/-- `k`-wise independence is monotone: a larger `k` gives a stronger condition, so `k`-wise
independence follows from `k'`-wise independence whenever `k ≤ k'`. -/
theorem kWiseIndep_mono {f : ∀ i, Ω → β i} {k k' : ℕ} {μ : Measure Ω}
    (h : kWiseIndep f k' μ) (hk : k ≤ k') : kWiseIndep f k μ := sorry

/-- Testing exactly `k` indices suffices if every smaller subfamily extends to that size. -/
theorem kWiseIndep_iff_forall_finset_card_eq {f : ∀ i, Ω → β i} {k : ℕ} {μ : Measure Ω}
    (hExt : ∀ J : Finset ι, J.card ≤ k → ∃ J' : Finset ι, J ⊆ J' ∧ J'.card = k) :
    kWiseIndep f k μ ↔ ∀ J : Finset ι, J.card = k → iIndepFun (J.restrict f) μ := by sorry

end ProbabilityTheory
