/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_3_2_Cosets
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

open scoped Pointwise

/-!
# Definition 6.3.2: cosets of `H` in `G`

Shoup, section 6.3. Historically, the equivalence classes of the congruence `a ≡ b (mod H)` on an
abelian group `G` (written additively, with subgroup `H`) are called the *cosets* of `H` in `G`,
and this terminology is adopted here. In the notation of Notation 6.3.2 the class of `a` is
`[a]_H`, and it is the coset `a + H := {a + h : h ∈ H}`, i.e. the scalar set action
`a +ᵥ (H : Set G)`.

No new mathematical object is introduced by this item. The class `[a]_H` is the equivalence class
of `a` for mathlib's coset relation `QuotientAddGroup.leftRel H`, i.e. the fiber
`{x : G | (x : G ⧸ H) = a}` of the coset class map; mathlib's
`QuotientAddGroup.eq_class_eq_leftCoset` identifies it with `a +ᵥ (H : Set G)`. The additive
bridges below are the source-facing entries; the multiplicative formulations of the same
identification are kept in `Ch6/Definition_6_3_2_Cosets.lean`. Representative terminology belongs
to Definition 6.3.3, and the partition and equal-size consequences to later items.
-/

public section

universe u

namespace Ch6

/-- `Definition 6.3.2`: the equivalence class `[a]_H` of `a` for the additive coset relation
`a ≡ b (mod H)`, i.e. the fiber `{x : G | (x : G ⧸ H) = a}` of the class map, is exactly the coset
`a + H = a +ᵥ (H : Set G)`. These equivalence classes are the *cosets* of `H` in `G`. -/
theorem cosetClass_eq_left_add_coset {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) :
    {x : G | (x : G ⧸ H) = a} = a +ᵥ (H : Set G) :=
  sorry

/-- `Definition 6.3.2 (1)`: the coset `a + H := {a + h : h ∈ H}` is the image of `H` under
translation by `a`, matching the source's set-builder presentation `[a]_H = a + H = {a + h}`. -/
theorem cosetClass_eq_image_add {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) :
    {x : G | (x : G ⧸ H) = a} = (fun h ↦ a + h) '' (H : Set G) :=
  sorry

/-- `Definition 6.3.2 (2)`: an element `b` lies in the coset class `[a]_H`, i.e. satisfies
`(b : G ⧸ H) = a`, exactly when `b` is congruent to `a` modulo `H` in the source's additive sense
`b - a ∈ H`. -/
theorem mem_cosetClass_iff_add {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    (b : G ⧸ H) = a ↔ AddCongruentMod H b a :=
  sorry

end Ch6

end

-- Canonical owners reused by Definition 6.3.2: mathlib's additive coset class/coset
-- identification, the orbit presentation of a coset, coset membership, and the Chapter 6
-- additive congruence bridge.
#check @QuotientAddGroup.eq_class_eq_leftCoset
#check @QuotientAddGroup.orbit_mk_eq_vadd
#check @QuotientAddGroup.leftRel_apply
#check @Set.mem_vadd_set
#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.cosetClass_eq_left_add_coset
#check @Ch6.cosetClass_eq_image_add
#check @Ch6.mem_cosetClass_iff_add
