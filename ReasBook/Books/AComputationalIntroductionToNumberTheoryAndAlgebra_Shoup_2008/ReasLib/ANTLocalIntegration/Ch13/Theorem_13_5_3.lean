/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Span.Defs

public section

/-!
# Theorem 13.5.3: families larger than a spanning family are dependent

Shoup, **Theorem 13.5.3** (Theorem 13.19, section 13.5, "Vector spaces and dimension"): if the
vector space `V` over a field `F` is spanned by a family of `n` elements, then every family of
`n + 1` elements of `V` is linearly dependent.

The spanning family is represented by `a : Fin n → V` with `Submodule.span F (Set.range a) = ⊤`,
the arbitrary family by `b : Fin (n + 1) → V`, and linear dependence by mathlib's canonical
`¬ LinearIndependent F b`. Mathlib's `linearIndependent_le_span` is the general cardinality bound
behind the statement; the companion below exposes its `Finset` form.
-/

universe u v w

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]

/-- Theorem 13.5.3 (Shoup Theorem 13.19): if a family `a : Fin n → V` spans `V`, then every
family `b : Fin (n + 1) → V` is linearly dependent (mathlib `linearIndependent_le_span`). -/
theorem linearDependent_fin_succ_of_span_card_le {n : ℕ} {a : Fin n → V}
    (hspan : Submodule.span F (Set.range a) = ⊤) (b : Fin (n + 1) → V) :
    ¬ LinearIndependent F b := by
      intro hb
      classical
      let s := (Finset.univ : Finset (Fin n)).image a
      have hs : (s : Set V) = Set.range a := by
        ext x
        simp [s]
      have hle : n + 1 ≤ s.card := by
        simpa using (linearIndependent_le_span_finset b hb s (hs.symm ▸ hspan))
      have hbound : s.card ≤ n := by
        simpa [s] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := a))
      omega

/-- Cardinality form of Theorem 13.5.3: a family indexed by `ι` spanning set `s` with more
elements than `s` is linearly dependent (mathlib `linearIndependent_le_span_finset`). -/
theorem linearDependent_of_le_span_finset {ι : Type w} [Fintype ι] (b : ι → V)
    (s : Finset V) (hspan : Submodule.span F (s : Set V) = ⊤) (hcard : s.card < Fintype.card ι) :
    ¬ LinearIndependent F b := by
      intro hi
      have hle : Fintype.card ι ≤ s.card := by
        simpa using linearIndependent_le_span_finset b hi s hspan
      exact (Nat.not_le_of_lt hcard) hle
