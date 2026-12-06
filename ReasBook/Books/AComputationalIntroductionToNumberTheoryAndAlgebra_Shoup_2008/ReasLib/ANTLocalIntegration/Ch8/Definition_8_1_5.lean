/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Definition 8.1.5: Boole's equality (8.7)

For a finite index set `I` and a pairwise disjoint family of events `{A_i}_{i ∈ I}`,

`P[⋃_{i∈I} A_i] = ∑_{i∈I} P[A_i]`.

Here `P` is read as the real-valued measure `μ.real` of a measure `μ` (for a finite distribution
`p : PMF Ω`, take `μ := p.toMeasure` with `[Fintype Ω]`), and the finite index set `I` is encoded
by a `[Fintype β]` index type, with the `Finset`-indexed analogue checked alongside. Mathlib's
measure-real additivity lemmas state this identity directly, so the item is a canonical-reuse
entry.
-/

public section

variable {α β : Type} [MeasurableSpace α]

open MeasureTheory Function

/-- Definition 8.1.5: Boole's equality (8.7). For a finite index type `β` and a pairwise disjoint
family of measurable events `{A_i}_{i∈β}` of finite measure,
`P[⋃_{i∈β} A_i] = ∑_{i∈β} P[A_i]`, with `P[·]` read as `μ.real`.

This is the canonical statement `MeasureTheory.measureReal_iUnion_fintype`, which requires
`[Fintype β]`, `Pairwise (Disjoint on f)`, measurability of each `f i`, and `μ (f i) ≠ ∞`;
for `μ = p.toMeasure` with `[Fintype Ω]` the finiteness hypotheses are automatic. -/
theorem booleEquality [Fintype β] (μ : Measure α) (f : β → Set α)
    (hdisj : Pairwise (Disjoint on f)) (hmeas : ∀ i, MeasurableSet (f i))
    (hfin : ∀ i, μ (f i) ≠ (⊤ : ENNReal)) :
    μ.real (⋃ i, f i) = ∑ i, μ.real (f i) :=
  sorry

#check @MeasureTheory.measureReal_iUnion_fintype
#check @MeasureTheory.measureReal_biUnion_finset

end
