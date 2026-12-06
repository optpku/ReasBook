/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.End

/-!
# Group isomorphisms and isomorphy of groups

Shoup, Definition 6.4.3 (§6.4 Group homomorphisms and isomorphisms): a group homomorphism
`ρ : G →+ G'` that is bijective is called a *group isomorphism* of `G` with `G'`; if such a
`ρ` exists one says `G` is *isomorphic* to `G'`, written `G ≅ G'`; and when `G = G'` such a
bijective homomorphism is called a *group automorphism* on `G`.

The three clauses are bridged to the canonical mathlib owners rather than re-bundled:

* clause (1), "bijective homomorphism", is the `Prop`-valued predicate
  `Ch6.IsGroupIso φ := Function.Bijective φ` on a raw bundled `φ : G →+ G'`;
* clause (2), "`G` is isomorphic to `G'`", is `Ch6.IsIsomorphic G G' := Nonempty (G ≃+ G')`,
  the chapter's dictionary for `≅` (compare Exercise 6.4.1);
* clause (3), "automorphism when `G = G'`", is owned by mathlib's `AddAut G` (i.e. `G ≃+ G`),
  which the companion `isAutomorphism_iff` identifies with the bijective self-homomorphisms.

Nothing here is a new bundled structure: the concrete isomorphism datum is mathlib's `AddEquiv`
(`≃+`), and `AddEquiv.ofBijective` converts a bijective hom into it. Later §6.4 items (for
example Theorem 6.22 on the inverse isomorphism) import this module directly instead of the full
source-facing item file.
-/

public section

universe u v

namespace Ch6

/-- Definition 6.4.3 (1): a group homomorphism `ρ : G →+ G'` is a *group isomorphism* of `G` with
`G'` precisely when `ρ` is bijective. This is the `Prop`-valued property of the raw homomorphism;
the bundled isomorphism datum is mathlib's `G ≃+ G'` constructed by `AddEquiv.ofBijective`. -/
def IsGroupIso {G : Type u} {G' : Type v} [AddGroup G] [AddGroup G'] (ρ : G →+ G') : Prop :=
  Function.Bijective ρ

/-- Unfolding companion for Definition 6.4.3 (1): the group-isomorphism property of a
homomorphism `ρ : G →+ G'` is exactly its bijectivity. -/
theorem isGroupIso_iff {G : Type u} {G' : Type v} [AddGroup G] [AddGroup G'] (ρ : G →+ G') :
    IsGroupIso ρ ↔ Function.Bijective ρ :=
  sorry

/-- Definition 6.4.3 (1) construction: a bijective group homomorphism `ρ : G →+ G'` is a group
isomorphism of `G` with `G'`, i.e. it yields the bundled isomorphism `G ≃+ G'` via
`AddEquiv.ofBijective`. This is the clause-(1)⇒bundled-datum bridge feeding clause (2). -/
theorem groupIsoEquivOfBijective {G : Type u} {G' : Type v} [AddGroup G] [AddGroup G']
    (ρ : G →+ G') (h : Function.Bijective ρ) : Nonempty (G ≃+ G') :=
  sorry

/-- Definition 6.4.3 (2): `G` is *isomorphic* to `G'`, written `G ≅ G'`, when some group
isomorphism `G ≃+ G'` exists. Carried as the proposition `Nonempty (G ≃+ G')`, the chapter's
dictionary for `≅` (compare Exercise 6.4.1). -/
def IsIsomorphic (G : Type u) (G' : Type v) [AddGroup G] [AddGroup G'] : Prop :=
  Nonempty (G ≃+ G')

/-- Unfolding companion for Definition 6.4.3 (2): isomorphy `G ≅ G'` is exactly the proposition
`Nonempty (G ≃+ G')` that a bundled group isomorphism exists. -/
theorem isIsomorphic_def (G : Type u) (G' : Type v) [AddGroup G] [AddGroup G'] :
    IsIsomorphic G G' ↔ Nonempty (G ≃+ G') := by
  unfold IsIsomorphic
  rfl

/-- Source-reading companion for Definition 6.4.3 (2): `G` is isomorphic to `G'` exactly when
there exists a bijective group homomorphism `ρ : G →+ G'`, recovering the source's "if such a
group isomorphism `ρ` exists" wording through clause (1). -/
theorem isIsomorphic_iff (G : Type u) (G' : Type v) [AddGroup G] [AddGroup G'] :
    IsIsomorphic G G' ↔ ∃ ρ : G →+ G', IsGroupIso ρ :=
  sorry

/-- Standard reflexive case of Definition 6.4.3 (2), the `G = G'` regime: every group is
isomorphic to itself, witnessed by the identity isomorphism `AddEquiv.refl G`. -/
theorem isIsomorphic_refl (G : Type u) [AddGroup G] : IsIsomorphic G G :=
  sorry

/-- Definition 6.4.3 (3): when `G = G'`, a group isomorphism of `G` with itself is a *group
automorphism* on `G`. The automorphism owner is mathlib's `AddAut G` (`G ≃+ G`), and this
companion identifies the bijective self-homomorphisms of clause (1) with the bundled `AddAut G`:
`ρ : G →+ G` is a group isomorphism iff it is (the underlying map of) some automorphism
`e : AddAut G`. -/
theorem isAutomorphism_iff {G : Type u} [AddGroup G] (ρ : G →+ G) :
    IsGroupIso ρ ↔ ∃ e : AddAut G, ⇑e = ρ :=
  sorry

end Ch6

end
