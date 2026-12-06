/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Setoid.Basic
public import Mathlib.Logic.Relation

/-!
# Definition 2.1.1

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 33.


See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 33.



This is exactly the canonical notion owned by Lean core: `Equivalence r` is a `Prop`-valued
structure on a relation `r : α → α → Prop` with fields `refl`, `symm`, `trans`, so "binary relation
`∼` on the set `S`" is formalized as `r : α → α → Prop`. The bundled, data-carrying counterpart is
the core class `Setoid α = ⟨r, iseqv : Equivalence r⟩`, which is the owner used by `Quotient` and by
the congruence material of this chapter. The mathlib-internal typeclass view `IsEquiv α r` is
reachable from `Equivalence r` through `equivalence_iff_isEquiv`, and the individual clauses are
re-exported componentwise by `Equivalence.stdRefl`, `Equivalence.stdSymm` and
`Equivalence.isTrans`. The source wording is therefore recorded through the existing API: there is
no separate project owner, and no redundant alias is introduced.

The sentence following the definition in the source, which describes the equivalence class
`{x ∈ S : x ∼ a}` of an element `a`, is not part of this item; its owner is `Setoid`/`Quotient`
and it belongs with Theorem 2.1.
-/

/- Definition 2.1.1: a binary relation `∼` on a set `S` is an equivalence relation when it is
reflexive, symmetric and transitive. This is exactly the core structure `Equivalence r` on a
relation `r : α → α → Prop`, whose fields `refl`, `symm`, `trans` are the three source clauses; the
bundled core class `Setoid α = ⟨r, iseqv : Equivalence r⟩` is the owner used downstream by
`Quotient` and by the congruences of this chapter, and the typeclass view `IsEquiv α r` is reached
from `Equivalence r` through `equivalence_iff_isEquiv`. The canonical reuse entry checked below
records the structure, its three fields, the bundled class, the componentwise and typeclass
bridges, and the quotient API it feeds. -/
#check Equivalence
#check @Equivalence.mk
#check Equivalence.refl
#check Equivalence.symm
#check Equivalence.trans
#check Setoid
#check Setoid.r
#check Setoid.iseqv
#check @Setoid.mk
#check IsEquiv
#check Equivalence.of_isEquiv
#check IsEquiv.of_equivalence
#check equivalence_iff_isEquiv
#check Equivalence.stdRefl
#check Equivalence.stdSymm
#check Equivalence.isTrans
#check Equivalence.isEquiv
#check Equivalence.comap
#check Setoid.ker
#check Setoid.map
#check Setoid.prod
#check Quotient.mk
#check Quotient.sound
#check Quotient.exact

universe u

-- The three defining clauses, restated for an abstract relation on `S` (a type `α`): reflexivity,
-- symmetry and transitivity, each read off the corresponding field of `Equivalence r`.
example {α : Sort u} (r : α → α → Prop) (h : Equivalence r) : ∀ a, r a a :=
  fun a ↦ h.refl a
example {α : Sort u} (r : α → α → Prop) (h : Equivalence r) : ∀ a b, r a b → r b a :=
  fun _ _ ↦ h.symm
example {α : Sort u} (r : α → α → Prop) (h : Equivalence r) : ∀ a b c, r a b → r b c → r a c :=
  fun _ _ _ ↦ h.trans

-- The bundled view: an `Equivalence` witness is exactly what a `Setoid` stores, so any `Setoid`
-- yields an equivalence relation on its carrier, and conversely a relation together with such a
-- witness bundles into a `Setoid`.
example {α : Type u} (s : Setoid α) : Equivalence s.r :=
  s.iseqv
example {α : Type u} (r : α → α → Prop) (h : Equivalence r) : Setoid α :=
  Setoid.mk r h

-- The bridge between the plain source-facing structure and the mathlib-internal class view.
example (α : Sort u) (r : α → α → Prop) : Equivalence r ↔ IsEquiv α r :=
  equivalence_iff_isEquiv r

-- Canonical examples of the notion: equality and logical equivalence.
example (α : Sort u) : Equivalence (· = · : α → α → Prop) :=
  (equivalence_iff_isEquiv (· = · : α → α → Prop)).mpr (eq_isEquiv α)
example : Equivalence Iff :=
  (equivalence_iff_isEquiv Iff).mpr iff_isEquiv
