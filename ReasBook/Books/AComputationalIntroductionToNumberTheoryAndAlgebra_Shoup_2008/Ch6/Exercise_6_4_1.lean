/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Exercise 6.4.1: "is isomorphic to" is an equivalence relation on abelian groups

Shoup, Exercise 6.22 (carried under this item's label `Exercise 6.4.1`): the "is isomorphic to"
relation `≅` on abelian groups is an equivalence relation. That is, for all abelian groups
`G₁, G₂, G₃`:

(a) `G₁ ≅ G₁` (reflexivity);
(b) `G₁ ≅ G₂` implies `G₂ ≅ G₁` (symmetry);
(c) `G₁ ≅ G₂` and `G₂ ≅ G₃` implies `G₁ ≅ G₃` (transitivity).

Translation. The source's `G ≅ H` for abelian groups is the bundled additive-group isomorphism
`G ≃+ H` (`AddEquiv`), and its propositional reading "there is an isomorphism" is
`Nonempty (G ≃+ H)`. The three clauses are exactly the canonical mathlib facts `AddEquiv.refl`
(reflexivity), `AddEquiv.symm` (symmetry), and `AddEquiv.trans` (transitivity).

Exercise 6.4.1 (1): reflexivity of `≅` on abelian groups: `G₁ ≅ G₁`, i.e. `Nonempty (G₁ ≃+ G₁)`,
witnessed by the identity isomorphism `AddEquiv.refl G₁`.
-/

public section

universe u v w

/-
Exercise 6.4.1 (1)
For every abelian group `G₁`, the identity additive equivalence witnesses `Nonempty (G₁ ≃+ G₁)`.
-/
#check (fun (G₁ : Type u) [AddCommGroup G₁] =>
  (⟨AddEquiv.refl G₁⟩ : Nonempty (G₁ ≃+ G₁)))

/-
Exercise 6.4.1 (2)
For abelian groups `G₁, G₂`, every additive equivalence `e : G₁ ≃+ G₂` yields
`Nonempty (G₂ ≃+ G₁)`, witnessed by the inverse equivalence `e.symm`.
-/
#check (fun {G₁ : Type u} {G₂ : Type v} [AddCommGroup G₁] [AddCommGroup G₂] (e : G₁ ≃+ G₂) =>
  (⟨e.symm⟩ : Nonempty (G₂ ≃+ G₁)))

/-
Exercise 6.4.1 (3)
For abelian groups `G₁, G₂, G₃`, additive equivalences `e₁ : G₁ ≃+ G₂` and `e₂ : G₂ ≃+ G₃`
yield `Nonempty (G₁ ≃+ G₃)`, witnessed by the composite equivalence `e₁.trans e₂`.
-/
#check (fun {G₁ : Type u} {G₂ : Type v} {G₃ : Type w} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] (e₁ : G₁ ≃+ G₂) (e₂ : G₂ ≃+ G₃) =>
  (⟨e₁.trans e₂⟩ : Nonempty (G₁ ≃+ G₃)))
