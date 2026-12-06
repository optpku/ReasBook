/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Definition 8.1.7: essentially equal probability distributions

Two discrete laws are essentially equal when their restrictions to their positive-mass supports
agree. If both sample spaces are viewed as subsets of an ambient outcome type, first transport
the point masses to that type. Outcomes absent from one sample space have mass zero there.
-/

namespace PMF

@[expose] public section

/-- On a common sample space, support equality and equal masses on the support. -/
def EssentiallyEqual {α : Type u} [MeasurableSpace α] (p q : PMF α) : Prop :=
  p.support = q.support ∧ ∀ x ∈ p.support, p x = q x

/-- Same outcome labels viewed in a common ambient type. The embeddings may have different
ranges, since adding or dropping zero-mass outcomes does not change essential equality. -/
def EssentiallyEqualIn {α : Type u} {β : Type v} {γ : Type w}
    (i : α ↪ γ) (j : β ↪ γ) (p : PMF α) (q : PMF β) : Prop :=
  p.map i = q.map j

/-- The special case of changing labels along a measurable equivalence of entire spaces. -/
def EssentiallyEqualOn {α β : Type u} [MeasurableSpace α] [MeasurableSpace β] (e : α ≃ᵐ β)
    (p : PMF α) (q : PMF β) : Prop :=
  p.map e = q

/-- In the same space, agreement on the support determines every mass. -/
theorem essentiallyEqual_iff_eq {α : Type u} [MeasurableSpace α] (p q : PMF α) :
    p.EssentiallyEqual q ↔ p = q := by sorry

/-- The embedded restrictions have identical support and masses on that support. -/
theorem essentiallyEqualIn_iff_support_and_mass {α : Type u} {β : Type v} {γ : Type w}
    (i : α ↪ γ) (j : β ↪ γ) (p : PMF α) (q : PMF β) :
    p.EssentiallyEqualIn i j q ↔
      (p.map i).support = (q.map j).support ∧
        ∀ x ∈ (p.map i).support, (p.map i) x = (q.map j) x := by sorry

/-- Normal form of essential equality on a common sample space: the restriction of `p` to its
support equals the restriction of `q` to its support. -/
theorem essentiallyEqual_iff_restrict {α : Type u} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p q : PMF α) :
    p.EssentiallyEqual q ↔ p.toMeasure.restrict p.support = q.toMeasure.restrict q.support :=
  sorry

/-- Transport normal form: essential equality along a measurable equivalence is the defining
equation relating the transported restricted measure of `p` to the restricted measure of `q`. -/
theorem essentiallyEqualOn_iff_comap {α β : Type u} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass α] [MeasurableSingletonClass β] (e : α ≃ᵐ β) (p : PMF α) (q : PMF β) :
    p.EssentiallyEqualOn e q ↔
      (p.toMeasure.restrict p.support).map e = q.toMeasure.restrict q.support :=
  sorry

/-- Essential equality on a common sample space is essential equality along the identity measurable
equivalence. -/
theorem essentiallyEqual_iff_essentiallyEqualOn_refl {α : Type u} [MeasurableSpace α]
    (p q : PMF α) :
    p.EssentiallyEqual q ↔ p.EssentiallyEqualOn (MeasurableEquiv.refl α) q :=
  sorry

/-- Essential equality of two distributions on the same sample space is the same relation read in
either order. -/
theorem essentiallyEqual_comm {α : Type u} [MeasurableSpace α] (p q : PMF α) :
    p.EssentiallyEqual q ↔ q.EssentiallyEqual p :=
  sorry

/-- Every probability distribution is essentially equal to itself. -/
theorem essentiallyEqual_refl {α : Type u} [MeasurableSpace α] (p : PMF α) :
    p.EssentiallyEqual p :=
  sorry

/-- Exact equality of probability distributions implies essential equality. -/
theorem essentiallyEqual_of_eq {α : Type u} [MeasurableSpace α] {p q : PMF α} (h : p = q) :
    p.EssentiallyEqual q :=
  sorry

/-- Source presentation of essential equality on a common sample space: if two distributions have
the same support and the same mass at every point of that support, then they are essentially
equal. -/
theorem essentiallyEqual_of_support_eq_apply_eq {α : Type u} [MeasurableSpace α] {p q : PMF α}
    (h_supp : p.support = q.support) (h_apply : ∀ ω ∈ p.support, p ω = q ω) :
    p.EssentiallyEqual q :=
  sorry

end

end PMF
