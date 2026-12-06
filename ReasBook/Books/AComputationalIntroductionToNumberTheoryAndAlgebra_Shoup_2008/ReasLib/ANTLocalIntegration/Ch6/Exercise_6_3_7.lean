/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_3_2_Cosets

open scoped Pointwise

/-!
# Exercise 6.3.7: the coset of a sum is the pointwise sum of the cosets

Shoup, Exercise 6.21 (labelled Exercise 6.3.7 here), section 6.3 *Cosets and quotient groups*. Let
`H` be a subgroup of an abelian group `G`, written additively, and let `a, b ∈ G`. Then
`[a + b]_H = {x + y : x ∈ [a]_H, y ∈ [b]_H}`: the coset of `a + b` is the pointwise sum of the
cosets `[a]_H` and `[b]_H`.

The coset `[a]_H = a +ᵥ (H : Set G)` and its membership/image characterisations are the reviewed
project API `Ch6.mem_leftAddCoset_iff` and `Ch6.leftAddCoset_eq_image` in `Ch6.Notation_6_3_2`,
and the action-additivity law `add_vadd` supplies the source identity. Here the labelled entry
`exercise_6_3_7` records the source equality at the level of coset sets, the bridge
`exercise_6_3_7_class` gives the class-set membership bridge to the coset `(a + b) +ᵥ (H : Set G)`,
and the atomic companion `exercise_6_3_7_mem` rewrites membership in the pointwise sum.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.3.7: for a subgroup `H` of an abelian additive group `G` and `a, b ∈ G`, the
coset `[a + b]_H = (a + b) +ᵥ (H : Set G)` equals the pointwise sum
`(a +ᵥ (H : Set G)) + (b +ᵥ (H : Set G))` of the cosets `[a]_H` and `[b]_H`. The pointwise sum is
mathlib's set addition, whose members are exactly the `x + y` with `x ∈ [a]_H` and `y ∈ [b]_H`,
recovering the source's `{x + y : x ∈ [a]_H, y ∈ [b]_H}`. -/
theorem exercise_6_3_7 {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b : G) :
    (a +ᵥ (H : Set G)) + (b +ᵥ (H : Set G)) = (a + b) +ᵥ (H : Set G) :=
  sorry

/-- Quotient-class bridge for the coset-of-a-sum identity: the class-set presentation of the
source's `[a + b]_H`. An element `z` lies in the coset `(a + b) +ᵥ (H : Set G)` exactly when its
coset class is `(a + b : G ⧸ H)`, i.e. `z ∈ [a + b]_H`, connecting `exercise_6_3_7` to the
quotient-group classes. -/
theorem exercise_6_3_7_class {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b z : G) :
    (z : G ⧸ H) = (a + b : G ⧸ H) ↔ z ∈ (a + b) +ᵥ (H : Set G) :=
  sorry

/-- Membership form of the coset-of-a-sum identity: an element lies in the pointwise sum of the
cosets `[a]_H` and `[b]_H`, i.e. is `x + y` with `x ∈ [a]_H` and `y ∈ [b]_H`, exactly when it
lies in the coset `[a + b]_H`. -/
theorem exercise_6_3_7_mem {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (a b z : G) :
    z ∈ (a +ᵥ (H : Set G)) + (b +ᵥ (H : Set G)) ↔ z - (a + b) ∈ H :=
  sorry

end Ch6

end
