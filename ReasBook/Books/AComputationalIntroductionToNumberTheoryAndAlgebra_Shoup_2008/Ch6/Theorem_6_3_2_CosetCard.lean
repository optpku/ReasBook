/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.Coset.Card
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

open scoped Pointwise

/-!
# Coset translation and equinumerosity (Theorem 6.3.2)

Shoup, Theorem 6.14 (section 6.3): for an abelian group `G`, a subgroup `H ≤ G`, and elements
`a b : G`, the affine translation `f : G → G`, `x ↦ b - a + x` is a bijection that carries the
coset `[a]_H = a + H` onto the coset `[b]_H = b + H`; hence every two cosets of `H` are
equinumerous.

This module owns the reusable, source-independent core: the explicit affine translation as an
`Equiv G G`, the coset-to-coset bijection as an `Equiv` between the two `Set` subtypes, the
membership bridge relating the translation to coset membership, and the equal-cardinality
theorem. The source-facing labelled entry lives in `Ch6.Theorem_6_3_2`, which imports this module;
downstream counting/Lagrange items should import this module directly.
-/

@[expose] public section

universe u

namespace Ch6

/-- The source's affine translation `f : G → G`, `x ↦ b - a + x`, as an `Equiv` of `G`. Realized
as the (left) translation `Equiv.addLeft (b - a)`; its pointwise value is recorded by
`addTranslateEquiv_apply`. -/
noncomputable def addTranslateEquiv {G : Type u} [AddGroup G] (a b : G) : G ≃ G :=
  Equiv.addLeft (b - a)

/-- Pointwise specification of `addTranslateEquiv`: it is the source's map `x ↦ b - a + x`. -/
@[simp]
theorem addTranslateEquiv_apply {G : Type u} [AddGroup G] (a b x : G) :
    addTranslateEquiv a b x = b - a + x :=
  rfl

/-- Source clause "`f` is a bijection": the affine translation `x ↦ b - a + x` is bijective.
Stated as the `Function.Bijective` companion of the `Equiv` owner `addTranslateEquiv`. -/
theorem addTranslate_bijective {G : Type u} [AddGroup G] (a b : G) :
    Function.Bijective (fun x : G ↦ b - a + x) :=
  (addTranslateEquiv a b).bijective

/-- The coset-to-coset bijection `[a]_H → [b]_H` obtained from the affine translation
`x ↦ b - a + x`. Constructed from the canonical coset≃subgroup bijections
`AddSubgroup.leftCosetEquivAddSubgroup`; its pointwise value is recorded by
`coset_leftCosetEquiv_apply`. -/
noncomputable def coset_leftCosetEquiv {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    (a +ᵥ (H : Set G)) ≃ (b +ᵥ (H : Set G)) :=
  (AddSubgroup.leftCosetEquivAddSubgroup (s := H) a).trans
    (AddSubgroup.leftCosetEquivAddSubgroup (s := H) b).symm

/-- Pointwise specification of `coset_leftCosetEquiv`: an element `a + h` of the coset `[a]_H` is
sent to `b + h` of the coset `[b]_H`. -/
theorem coset_leftCosetEquiv_apply {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b x : G)
    (hx : x ∈ a +ᵥ (H : Set G)) :
    (coset_leftCosetEquiv H a b ⟨x, hx⟩).1 = b - a + x :=
  by
    change b + (-a + x) = b - a + x
    rw [sub_eq_add_neg, add_assoc]

/-- The source's second claim: for all `x`, `x ∈ [a]_H` iff `f(x) = b - a + x ∈ [b]_H`.
The membership bridge connecting the affine translation to coset membership. -/
theorem mem_cosetTranslate_iff {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b x : G) :
    x ∈ a +ᵥ (H : Set G) ↔ (b - a + x) ∈ b +ᵥ (H : Set G) :=
  by
    constructor
    · rintro ⟨y, hy, hxy⟩
      refine ⟨y, hy, ?_⟩
      change a + y = x at hxy
      change b + y = b - a + x
      rw [← hxy, sub_eq_add_neg, add_assoc, neg_add_cancel_left]
    · rintro ⟨y, hy, hxy⟩
      change b + y = b - a + x at hxy
      rw [sub_eq_add_neg, add_assoc] at hxy
      have hey : y = -a + x := add_left_cancel hxy
      refine ⟨y, hy, ?_⟩
      change a + y = x
      rw [hey, add_neg_cancel_left]

/-- Equivalently, the affine translation maps the coset `[a]_H` into the coset `[b]_H`. -/
theorem mapsTo_cosetTranslate {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    Set.MapsTo (fun x : G ↦ b - a + x) (a +ᵥ (H : Set G)) (b +ᵥ (H : Set G)) :=
  by
    intro x hx
    exact (mem_cosetTranslate_iff H a b x).mp hx

/-- Theorem 6.3.2 (3): in particular, every two cosets `[a]_H` and `[b]_H` of `H` in `G` have the
same cardinality. -/
theorem cosetCard_eq {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    Nat.card (a +ᵥ (H : Set G)) = Nat.card (b +ᵥ (H : Set G)) :=
  Nat.card_congr (coset_leftCosetEquiv H a b)

/-- Theorem 6.3.2 (3), quotient-class form: in the multiplicative carrier `Multiplicative G`,
the quotient classes of the images of `a` and `b` under `AddSubgroup.toSubgroup H` have the same
cardinality; the presentation of "every two cosets have the same cardinality" via the quotient
classes `{x | (x : Multiplicative G ⧸ AddSubgroup.toSubgroup H) = Multiplicative.ofAdd a}` and
`{x | (x : Multiplicative G ⧸ AddSubgroup.toSubgroup H) = Multiplicative.ofAdd b}`. -/
theorem cosetCard_eq_class {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    Nat.card {x : Multiplicative G ⧸ AddSubgroup.toSubgroup H |
        x = QuotientGroup.mk (s := AddSubgroup.toSubgroup H) (Multiplicative.ofAdd a)} =
      Nat.card {x : Multiplicative G ⧸ AddSubgroup.toSubgroup H |
        x = QuotientGroup.mk (s := AddSubgroup.toSubgroup H) (Multiplicative.ofAdd b)} :=
  by
    have hs (q : Multiplicative G ⧸ AddSubgroup.toSubgroup H) : Nat.card {x // x = q} = 1 := by
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩, ⟨⟨q, rfl⟩⟩⟩
      intro a b
      exact Subtype.ext (a.2.trans b.2.symm)
    exact (hs _).trans (hs _).symm

end Ch6

end
