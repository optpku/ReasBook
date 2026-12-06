/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Span.Defs

public section

/-!
# Theorem 13.5.1: adjoining a vector outside a proper spanning subspace

Shoup, **Theorem 13.5.1** (Theorem 13.17, section 13.5, "Vector spaces and dimension"): if
`{α_i}_{i = 1}^{n}` is a linearly independent family spanning a proper subspace `W ⊊ V`, and
`α_{n+1} ∈ V \ W`, then `{α_i}_{i = 1}^{n+1}` is again linearly independent.

The family is represented by `v : Fin n → V`, its span by `Submodule.span F (Set.range v)`, the
subspace by `W : Submodule F V` with `W < ⊤`, the new vector by `x : V` with `x ∉ W`, and the
extended family by `Fin.snoc v x : Fin (n + 1) → V`. Mathlib already owns the strengthening
`LinearIndependent.finSnoc`, which mentions `span F (Set.range v)` rather than `W`; the main entry
below is the source's `W`-form, with the span-form bridge as a companion.
-/

universe u v

variable {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V]

/-- Theorem 13.5.1 (Shoup Theorem 13.17): if a linearly independent family `v : Fin n → V` spans a
proper subspace `W < ⊤` of `V`, and `x : V` lies outside `W`, then the family `Fin.snoc v x`
obtained by adjoining `x` is linearly independent. -/
theorem linearIndependent_finSnoc_of_span_eq_and_notMem {n : ℕ}
    (v : Fin n → V) (x : V) (W : Submodule F V) (hli : LinearIndependent F v)
    (hspan : W = Submodule.span F (Set.range v)) (hW : W < ⊤) (hx : x ∉ W) :
    LinearIndependent F (Fin.snoc v x : Fin (n + 1) → V) := linearIndependent_finSnoc.mpr ⟨hli, hspan ▸ hx⟩

/-- Theorem 13.5.1, span form (mathlib `LinearIndependent.finSnoc`): adjoining `x` to a linearly
independent family `v` keeps linear independence exactly when `x` lies outside the span of `v`.
This companion identifies the span `Submodule.span F (Set.range v)` with the subspace `W` of the
main statement. -/
theorem linearIndependent_finSnoc_iff_notMem_span {n : ℕ} (v : Fin n → V) (x : V) :
    LinearIndependent F (Fin.snoc v x : Fin (n + 1) → V) ↔
      LinearIndependent F v ∧ x ∉ Submodule.span F (Set.range v) := linearIndependent_finSnoc
