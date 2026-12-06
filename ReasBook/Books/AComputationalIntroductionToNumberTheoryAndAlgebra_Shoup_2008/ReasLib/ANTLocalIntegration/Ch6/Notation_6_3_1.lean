/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2
public import Mathlib.GroupTheory.Coset.Basic

open scoped Pointwise

/-!
# Notation 6.3.1: the equivalence class `[a]_H` and the coset `a + H`

Shoup, section 6.3, Notation 6.3.1: for an abelian group `G` written additively and a subgroup `H`,
the congruence `a ≡ b (mod H)`, meaning `a - b ∈ H`, is an equivalence relation
(Theorem 6.3.1), so `G` is partitioned into equivalence classes. The class of `a : G` is written
`[a]_H`, and

`x ∈ [a]_H ↔ x ≡ a (mod H) ↔ x = a + h` for some `h ∈ H`,

so `[a]_H = a + H := {a + h : h ∈ H}`; in particular `[0]_H = H`.

Translation. The class `[a]_H` is the fiber `{x : G | (x : G ⧸ H) = a}` of the additive quotient
map for the coset relation, rendered by the owner `addClass H a` (and written in the docstrings as
`[a]_H`). The congruence `x ≡ a (mod H)` is the project predicate `Ch6.AddCongruentMod`, and the
coset `a + H` is mathlib's pointwise translation `a +ᵥ (H : Set G)`, already used by
`Ch6.mem_leftAddCoset_iff` in Notation 6.3.2. The class/coset identity and its image form have
additive canonical owners in Definition 6.3.2 (`Ch6.cosetClass_eq_left_add_coset`,
`Ch6.cosetClass_eq_image_add`, from `Ch6/Definition_6_3_2.lean`) and are restated here as
companions of `addClass`.
-/

/-
Canonical owners reused by Notation 6.3.1.
-/
#check @QuotientAddGroup.eq_class_eq_leftCoset
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.mem_leftAddCoset_iff
#check @Ch6.leftAddCoset_eq_image
#check @Ch6.cosetClass_eq_left_add_coset
#check @Ch6.cosetClass_eq_image_add

public section

universe u

open QuotientAddGroup

namespace Ch6

/-- Notation 6.3.1: the equivalence class `[a]_H` of `a : G` modulo the subgroup `H`, as a subset of
`G`. It is the fiber `{x : G | (x : G ⧸ H) = a}` of the additive quotient map, i.e. the set of all
`x` congruent to `a` modulo `H`; the source's bracket notation `[a]_H` is rendered as
`addClass H a`. -/
def addClass {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) : Set G :=
  {x : G | (x : G ⧸ H) = a}

/-- Notation 6.3.1 (1): the source's `x ∈ [a]_H ↔ x ≡ a (mod H)`, i.e. the class of `a` consists
exactly of the elements `x` with `x - a ∈ H`. -/
theorem mem_addClass_iff_congruent {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a x : G) :
    x ∈ addClass H a ↔ AddCongruentMod H x a :=
  sorry

/-- Notation 6.3.1 (2): the source's `x ∈ [a]_H ↔ x = a + h` for some `h ∈ H`. -/
theorem mem_addClass_iff_exists_add {G : Type u} [AddGroup G] (H : AddSubgroup G) (a x : G) :
    x ∈ addClass H a ↔ ∃ h ∈ H, x = a + h :=
  sorry

/-- Notation 6.3.1 (3): the class `[a]_H` equals the coset `a + H = a +ᵥ (H : Set G)`. -/
theorem addClass_eq_leftAddCoset {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) :
    addClass H a = a +ᵥ (H : Set G) :=
  sorry

/-- Notation 6.3.1 (4): the coset `[a]_H = a + H` in set-builder form, as the image of `H` under
translation by `a`: `{a + h : h ∈ H}`. -/
theorem addClass_eq_image_add {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) :
    addClass H a = (fun h ↦ a + h) '' (H : Set G) :=
  sorry

/-- Notation 6.3.1 (5): the class of the identity is the subgroup itself, `[0]_H = H`. -/
theorem addClass_zero {G : Type u} [AddGroup G] (H : AddSubgroup G) :
    addClass H 0 = (H : Set G) :=
  sorry

end Ch6

end
