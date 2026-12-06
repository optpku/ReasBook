/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Theorem_6_3_2_CosetCard

open scoped Pointwise

/-!
# Theorem 6.3.2: affine translation of cosets

Shoup, Theorem 6.14 (section 6.3): if `G` is an abelian group, `H ≤ G` a subgroup, and `a b : G`,
then `f : G → G`, `x ↦ b - a + x` is a bijection carrying the coset `[a]_H = a + H` bijectively
onto the coset `[b]_H = b + H`. In particular every two cosets of `H` in `G` have the same
cardinality.

The reusable mathematics is owned by the sibling module `Ch6.Theorem_6_3_2_CosetCard`, which
defines the explicit affine `Equiv` `Ch6.addTranslateEquiv`, the coset-to-coset `Equiv`
`Ch6.coset_leftCosetEquiv`, the membership bridge `Ch6.mem_cosetTranslate_iff`, and the
equinumerosity theorems `Ch6.cosetCard_eq` / `Ch6.cosetCard_eq_class`. This file keeps the labelled
source-facing entry together with the canonical mathlib owners it reuses.
-/

@[expose] public section

universe u

namespace Ch6

/-- Theorem 6.3.2: for an abelian group `G`, a subgroup `H ≤ G`, and `a b : G`, the map
`f : G → G`, `x ↦ b - a + x` is a bijection whose restriction to the coset `[a]_H = a + H`
is a bijection `[a]_H ≃ [b]_H` onto the coset `[b]_H = b + H`; in particular the two cosets
have the same cardinality. -/
theorem coset_card_eq_coset_card {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    Nat.card (a +ᵥ (H : Set G)) = Nat.card (b +ᵥ (H : Set G)) :=
  cosetCard_eq H a b

/-- Theorem 6.3.2 (1): for an abelian group `G` and `a b : G`, the affine map `x ↦ b - a + x`
is a bijection of `G`. -/
theorem addTranslate_bijective_of_abelian {G : Type u} [AddCommGroup G] (a b : G) :
    Function.Bijective (fun x : G ↦ b - a + x) :=
  addTranslate_bijective a b

/-- Theorem 6.3.2 (2): the affine map `x ↦ b - a + x` restricts to a bijection from the coset
`[a]_H = a + H` to the coset `[b]_H = b + H`. -/
noncomputable def coset_leftCosetEquiv_of_abelian {G : Type u} [AddCommGroup G]
    (H : AddSubgroup G) (a b : G) : (a +ᵥ (H : Set G)) ≃ (b +ᵥ (H : Set G)) :=
  coset_leftCosetEquiv H a b

/-- Theorem 6.3.2 (2), pointwise form: the coset bijection `[a]_H ≃ [b]_H` sends `a + h` to
`b + h`; explicitly, the image of `x : [a]_H` is `b - a + x`. -/
theorem coset_leftCosetEquiv_of_abelian_apply {G : Type u} [AddCommGroup G] (H : AddSubgroup G)
    (a b x : G) (hx : x ∈ a +ᵥ (H : Set G)) :
    ((coset_leftCosetEquiv_of_abelian H a b) ⟨x, hx⟩).1 = b - a + x :=
  coset_leftCosetEquiv_apply H a b x hx

end Ch6

end

-- Canonical mathlib owners reused by Theorem 6.3.2 (the affine translation bijection and the
-- coset≃subgroup bijection) together with the source-facing `Ch6` bridge declarations.
#check @Equiv.addLeft
#check @Equiv.coe_addLeft
#check @Equiv.addRight
#check @AddSubgroup.leftCosetEquivAddSubgroup
#check @AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
-- Source-facing bridges owned by `Ch6.Theorem_6_3_2_CosetCard`.
#check @Ch6.addTranslateEquiv
#check @Ch6.addTranslateEquiv_apply
#check @Ch6.addTranslate_bijective
#check @Ch6.coset_leftCosetEquiv
#check @Ch6.mem_cosetTranslate_iff
#check @Ch6.mapsTo_cosetTranslate
#check @Ch6.cosetCard_eq
#check @Ch6.cosetCard_eq_class
#check @Ch6.coset_card_eq_coset_card
#check @Ch6.addTranslate_bijective_of_abelian
#check @Ch6.coset_leftCosetEquiv_of_abelian
#check @Ch6.coset_leftCosetEquiv_of_abelian_apply
