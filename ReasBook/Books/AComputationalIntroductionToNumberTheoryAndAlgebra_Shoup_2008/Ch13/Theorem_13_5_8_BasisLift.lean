/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Theorem 13.5.8 (foundation): linear independence and spanning for quotient-lift families

Reusable primitive API extracted from Shoup, **Theorem 13.5.8** (the Claim inside the proof of
Theorem 13.24, Chapter 13, §13.5 "Vector spaces and dimension").

Let `W` be a subspace of a vector space `V` over a field `K`, let `bQ : Basis ι K (V ⧸ W)` be a
basis of the quotient `V ⧸ W`, and let `bW : Basis κ K W` be a basis of `W`. Given an arbitrary
family `α : ι → V` of representatives of the quotient basis, constrained only by the value rule
`∀ i, W.mkQ (α i) = bQ i`, the concatenated family

`Sum.elim (fun j ↦ (bW j : V)) α`

is linearly independent and spans `V`. This is the source-faithful core, stated for arbitrary
representatives; mathlib's canonical bundled owner `Module.Basis.sumQuot` instead fixes the chosen
lifts `Quotient.out ∘ bQ`. The two clauses are independent: `linearIndependent_sumElim_mkQ` reuses
mathlib's `LinearIndependent.sumElim_of_quotient`, and `span_sumElim_mkQ` mirrors the spanning
computation inside `sumQuot`.

Later quotient and dimension items in Chapter 13 (for instance the finite-dimensional consequence
`dim V = dim W + dim (V ⧸ W)`) should import this module directly rather than the source-facing item
file.
-/

public section

universe u v w

namespace Module.Basis

variable {ι : Type u} {κ : Type v} {K : Type w}
variable [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- Linear independence of the concatenated family `Sum.elim (fun j ↦ (bW j : V)) α`, where
`bW : Basis κ K W` is a basis of a subspace `W : Submodule K V`, `bQ : Basis ι K (V ⧸ W)` is a
basis of the quotient, and `α : ι → V` is any family of representatives of the quotient basis,
i.e. `∀ i, W.mkQ (α i) = bQ i`. This is the linear-independence clause of Shoup Theorem 13.5.8
for arbitrary representatives, recovered in mathlib via `LinearIndependent.sumElim_of_quotient`
applied to `bW.linearIndependent` and the quotient lift `α`. -/
theorem linearIndependent_sumElim_mkQ (W : Submodule K V) (bW : Basis κ K W)
    (bQ : Basis ι K (V ⧸ W)) (α : ι → V) (hα : ∀ i, W.mkQ (α i) = bQ i) :
    LinearIndependent K (Sum.elim (fun j ↦ (bW j : V)) α) :=
  by
  apply LinearIndependent.sumElim_of_quotient bW.linearIndependent
  change LinearIndependent K (W.mkQ ∘ α)
  have hQ : (W.mkQ ∘ α) = (bQ : ι → V ⧸ W) := funext hα
  rw [hQ]
  exact bQ.linearIndependent

/-- Spanning of the concatenated family `Sum.elim (fun j ↦ (bW j : V)) α`, where `bW : Basis κ K W`
is a basis of a subspace `W : Submodule K V`, `bQ : Basis ι K (V ⧸ W)` is a basis of the quotient,
and `α : ι → V` is any family of representatives of the quotient basis
(`∀ i, W.mkQ (α i) = bQ i`). This is the spanning clause of Shoup Theorem 13.5.8: the combined
family spans all of `V`. -/
theorem span_sumElim_mkQ (W : Submodule K V) (bW : Basis κ K W)
    (bQ : Basis ι K (V ⧸ W)) (α : ι → V) (hα : ∀ i, W.mkQ (α i) = bQ i) :
    Submodule.span K (Set.range (Sum.elim (fun j ↦ (bW j : V)) α)) = ⊤ :=
  by
  rw [Set.Sum.elim_range, Submodule.span_union,
    show Set.range (fun j ↦ (bW j : V)) = W.subtype '' Set.range bW by aesop,
    ← Submodule.map_span, bW.span_eq, Submodule.map_top, Submodule.range_subtype,
    ← Submodule.map_mkQ_eq_top, Submodule.map_span, ← Set.range_comp,
    show (W.mkQ ∘ α) = (bQ : ι → V ⧸ W) from funext hα]
  exact bQ.span_eq

end Module.Basis
