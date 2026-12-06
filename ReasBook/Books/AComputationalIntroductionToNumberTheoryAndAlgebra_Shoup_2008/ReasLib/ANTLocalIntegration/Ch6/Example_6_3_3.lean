/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_3_2

open scoped Pointwise

/-!
# Example 6.3.3: all cosets of a subgroup have the same number of elements

In the preceding example the cosets of `H = 3G ≤ Z_6` each contained two elements. The general
reason is a translation: for cosets `a + H` and `b + H` of one additive subgroup `H`, the map
`x ↦ b - a + x` carries `a + H` bijectively onto `b + H`. The comparison bijection is recorded as
`Ch6.addLeftCosetEquiv`, and the uniform cardinality as the source-facing
`Ch6.example_6_3_3_uniform_cosets`.
-/

public section

universe u

namespace Ch6

/-- The translation by `b - a` identifies the coset `a + H` with the coset `b + H`, i.e. the
source's map `x ↦ b - a + x` restricted to `a + H`. -/
def addLeftCosetEquiv {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    (a +ᵥ (H : Set G)) ≃ (b +ᵥ (H : Set G)) :=
  (H.leftCosetEquivAddSubgroup a).trans (H.leftCosetEquivAddSubgroup b).symm

/-- Application formula of the coset comparison: `addLeftCosetEquiv H a b` sends `x` to
`b - a + x`. -/
theorem addLeftCosetEquiv_apply {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G)
    (x : a +ᵥ (H : Set G)) :
    ((addLeftCosetEquiv H a b x : (b +ᵥ (H : Set G) : Set G)) : G) = b - a + (x : G) :=
  sorry

/-- A point of the coset `a + H` translated by `b - a` lies in the coset `b + H`; this is the
membership bridge underlying `addLeftCosetEquiv`. -/
theorem mem_addLeftCoset_add_iff {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b x : G) :
    x ∈ a +ᵥ (H : Set G) ↔ b - a + x ∈ b +ᵥ (H : Set G) :=
  sorry

/-- Every coset `a + H` has the same cardinality as the subgroup `H`. -/
theorem card_addLeftCoset {G : Type u} [AddGroup G] (H : AddSubgroup G) (a : G) :
    Nat.card (a +ᵥ (H : Set G)) = Nat.card H :=
  sorry

/-- Any two cosets `a + H` and `b + H` of one subgroup have the same number of elements. -/
theorem card_addLeftCoset_eq_card {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    Nat.card (a +ᵥ (H : Set G)) = Nat.card (b +ᵥ (H : Set G)) :=
  sorry

/-- Example 6.3.3: in an additive group, each coset of a subgroup contains the same number of
elements; the preceding example over `ZMod 6` was a special case. -/
theorem example_6_3_3_uniform_cosets {G : Type u} [AddGroup G] (H : AddSubgroup G) (a b : G) :
    Nat.card (a +ᵥ (H : Set G)) = Nat.card (b +ᵥ (H : Set G)) :=
  sorry

end Ch6

end
