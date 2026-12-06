/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_5_8_BasisLift

/-!
# Theorem 13.5.8: a basis of `V` from a basis of `W` and a basis of `V ⧸ W`

Shoup, **Theorem 13.5.8** (the Claim inside the proof of Theorem 13.24, Chapter 13, §13.5 "Vector
spaces and dimension"): let `W` be a subspace of a vector space `V` over a field `F`, let
`{[α_i]_W}_{i = 1}^ℓ` be a basis of the quotient `V ⧸ W`, and let `{β_j}_{j = 1}^m` be a
basis of `W`. Then the concatenated family

`α_1, …, α_ℓ, β_1, …, β_m`   (source display (13.3))

is a basis of `V`. The source proves (13.3) spans `V` by reducing an arbitrary `γ : V` modulo `W`
and correcting by an element of `W`, and proves (13.3) linearly independent by applying the
quotient map and then using independence inside `W`.

The canonical, reusable owner of this construction in mathlib is `Module.Basis.sumQuot`, which
builds a basis of `V` from a basis of `W` and a basis of `V ⧸ W` using the canonical chosen
representatives of the quotient basis. The source is marginally more general: it fixes arbitrary
representatives `α_i : V` of the quotient basis, constrained only by `W.mkQ (α i) = bQ i`. The
labeled entry below records exactly this arbitrary-lift formulation, together with its two atomic
clauses (1) (spanning) and (2) (linear independence) so later items can reuse them separately; the
reusable core lives in the imported foundation module. The bundled main entry states that the
family `Sum.elim (fun j ↦ (bW j : V)) α` itself is a basis of `V`, recording the value of the basis
on both halves exactly as displayed in (13.3); it is stated as a genuine existence statement
using the stated representatives, since `Module.Basis.sumQuot` uses its own canonical quotient lifts rather than
the given representatives. The trailing `#check` block lists the canonical mathlib owners.

The family `Sum.elim (fun j ↦ (bW j : V)) α` indexes the `W`-basis `β_j` by `Sum.inl` and the
quotient representatives `α_i` by `Sum.inr`, with the two parts of display (13.3) exchanged to agree with mathlib's indexing.
-/

public section

universe u v w

variable {ι : Type u} {κ : Type v} {K : Type w}
variable [Field K] {V : Type*} [AddCommGroup V] [Module K V]

open Module Submodule

/-- Theorem 13.5.8 (1): the concatenated family `α_1, …, α_ℓ, β_1, …, β_m` of source
display (13.3) spans `V`. With `W : Submodule K V`, `bW : Basis κ K W`, `bQ : Basis ι K (V ⧸ W)`
and representatives `α : ι → V` of the quotient basis (`∀ i, W.mkQ (α i) = bQ i`), the family
`Sum.elim (fun j ↦ (bW j : V)) α` spans `V`. -/
theorem span_sumElim_of_forall_mkQ_eq (W : Submodule K V) (bW : Basis κ K W)
    (bQ : Basis ι K (V ⧸ W)) (α : ι → V) (hα : ∀ i, W.mkQ (α i) = bQ i) :
    Submodule.span K (Set.range (Sum.elim (fun j ↦ (bW j : V)) α)) = ⊤ :=
  Basis.span_sumElim_mkQ W bW bQ α hα

/-- Theorem 13.5.8 (2): the concatenated family `α_1, …, α_ℓ, β_1, …, β_m` of source
display (13.3) is linearly independent. With `W : Submodule K V`, `bW : Basis κ K W`,
`bQ : Basis ι K (V ⧸ W)` and representatives `α : ι → V` of the quotient basis
(`∀ i, W.mkQ (α i) = bQ i`), the family `Sum.elim (fun j ↦ (bW j : V)) α` is linearly
independent over `K`. -/
theorem linearIndependent_sumElim_of_forall_mkQ_eq (W : Submodule K V) (bW : Basis κ K W)
    (bQ : Basis ι K (V ⧸ W)) (α : ι → V) (hα : ∀ i, W.mkQ (α i) = bQ i) :
    LinearIndependent K (Sum.elim (fun j ↦ (bW j : V)) α) :=
  Basis.linearIndependent_sumElim_mkQ W bW bQ α hα

/-- Theorem 13.5.8: (Shoup, Claim in the proof of Theorem 13.24) let `V` be a `K`-vector space,
`W : Submodule K V` a subspace, `bQ : Basis ι K (V ⧸ W)` a basis of the quotient, `bW : Basis κ K W`
a basis of `W`, and `α : ι → V` any family of representatives of the quotient basis, i.e.
`∀ i, W.mkQ (α i) = bQ i`. Then the concatenated family of display (13.3),
`Sum.elim (fun j ↦ (bW j : V)) α`, is a basis of `V`: there is a basis `b : Basis (κ ⊕ ι) K V`
whose `W`-half is `b (Sum.inl j) = bW j` and whose quotient half is exactly `b (Sum.inr i) = α i`.
The `W`-half is indexed first, matching mathlib's `Module.Basis.sumQuot : Basis (κ ⊕ ι) K V`.
Clauses (1) and (2) above are the source's two independent halves of display (13.3). -/
theorem exists_basis_sumElim (W : Submodule K V) (bW : Basis κ K W)
    (bQ : Basis ι K (V ⧸ W)) (α : ι → V) (hα : ∀ i, W.mkQ (α i) = bQ i) :
    ∃ b : Basis (κ ⊕ ι) K V,
      (∀ j : κ, b (Sum.inl j) = (bW j : V)) ∧ ∀ i : ι, b (Sum.inr i) = α i :=
  by
  let b := Basis.mk (linearIndependent_sumElim_of_forall_mkQ_eq W bW bQ α hα)
    (span_sumElim_of_forall_mkQ_eq W bW bQ α hα).ge
  exact ⟨b, fun j ↦ by simp [b], fun i ↦ by simp [b]⟩

end

/-!
Canonical owners consumed by this item (the `β_j` half is `sumQuot`'s `W`-component and the `α_i`
half its quotient lift):

* `Module.Basis.sumQuot`, `Module.Basis.sumQuot_inl`, `Module.Basis.sumQuot_inr` — the canonical
  construction of a basis of `V` from a basis of `W` and a basis of `V ⧸ W`, with its value on the
  `W`- and quotient-coordinate halves.
* `Module.Basis.linearIndependent`, `Module.Basis.span_eq` — the independence and spanning clauses
  of any basis, the two conclusions of the bundled entry.
* `Submodule.mkQ`, `Submodule.mkQ_apply` — the quotient map whose value on `α i` is the quotient
  basis vector `bQ i`.
-/

#check @Module.Basis.sumQuot
#check @Module.Basis.sumQuot_inl
#check @Module.Basis.sumQuot_inr
#check @Module.Basis.linearIndependent
#check @Module.Basis.span_eq
#check @Submodule.mkQ
#check @Submodule.mkQ_apply
