/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_3_2_FiveCosets
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The renaming `Z_6 / 3G ≃+ Z_3`

Shoup, Example 6.32 (labelled Example 6.3.5 here): the quotient `G / H` with `G = ZMod 6` and
`H = 3G` is a renaming of `ZMod 3`. This module owns the reusable primitive API: the reduction
map modulo `3`, its section, the kernel identification `3G = ker(reduction)`, and the resulting
additive equivalence `Ch6.quotientSixModThreeEquivZModThree` together with its computation and
image lemmas.
-/

public section

namespace Ch6

/-- The divisibility `3 ∣ 6` needed by the reduction map `ZMod 6 →+* ZMod 3`. -/
instance instFactThreeDvdSix : Fact ((3 : ℕ) ∣ 6) := ⟨2, rfl⟩

/-- The reduction map `ZMod 6 →+* ZMod 3`, `[a] ↦ [a]_3`. -/
def reduceSixThree : ZMod 6 →+* ZMod 3 :=
  ZMod.castHom (Fact.out : (3 : ℕ) ∣ 6) (ZMod 3)

/-- The right inverse of the reduction map `ZMod 6 → ZMod 3`, sending the class of `a` modulo `3`
to the class of `a` modulo `6`. -/
def zmodSixSection (y : ZMod 3) : ZMod 6 := (ZMod.cast y : ZMod 6)

/-- The section `zmodSixSection` is a right inverse of the reduction modulo `3`. -/
theorem castHom_six_three_section (y : ZMod 3) :
    reduceSixThree (zmodSixSection y) = y :=
  sorry

/-- The subgroup `H = 3G = {[0], [3]}` is the kernel of the reduction map `ZMod 6 → ZMod 3`. -/
theorem zmultiples_six_subgroup :
    threeMulZModSix = reduceSixThree.toAddMonoidHom.ker :=
  sorry

/-- The canonical identification of the quotient `Z_6 / 3G` with the quotient of `Z_6` by the
kernel of reduction modulo `3`. -/
def quotientSixModThreeEquivKer :
    quotientSixModThree ≃+ ZMod 6 ⧸ reduceSixThree.toAddMonoidHom.ker :=
  QuotientAddGroup.quotientAddEquivOfEq zmultiples_six_subgroup

/-- The renaming `Z_6 / 3G ≃+ Z_3` of the example, sending the coset `[a]_H` to the residue class
of `a` modulo `3`. -/
def quotientSixModThreeEquivZModThree : quotientSixModThree ≃+ ZMod 3 :=
  quotientSixModThreeEquivKer.trans
    (QuotientAddGroup.quotientKerEquivOfRightInverse reduceSixThree.toAddMonoidHom zmodSixSection
      castHom_six_three_section)

/-- Construction equation for the renaming `Z_6 / 3G ≃+ Z_3`. -/
theorem quotientSixModThreeEquivZModThree_eq :
    quotientSixModThreeEquivZModThree =
      (QuotientAddGroup.quotientAddEquivOfEq zmultiples_six_subgroup).trans
        (QuotientAddGroup.quotientKerEquivOfRightInverse reduceSixThree.toAddMonoidHom
          zmodSixSection castHom_six_three_section) :=
  sorry

/-- The renaming sends the coset `[a]_H` of `[a] ∈ Z_6` to the residue class of `a` modulo `3`. -/
theorem quotientSixModThreeEquivZModThree_apply (a : ZMod 6) :
    quotientSixModThreeEquivZModThree (cosetSix a) = (ZMod.cast a : ZMod 3) :=
  sorry

/-- The renaming sends `α = {[0], [3]}` to the class of `0` modulo `3`. -/
theorem quotientSixModThreeEquivZModThree_zero :
    quotientSixModThreeEquivZModThree cosetSixZero = 0 :=
  sorry

/-- The renaming sends `β = {[1], [4]}` to the class of `1` modulo `3`. -/
theorem quotientSixModThreeEquivZModThree_one :
    quotientSixModThreeEquivZModThree cosetSixOne = 1 :=
  sorry

/-- The renaming sends `γ = {[2], [5]}` to the class of `2` modulo `3`. -/
theorem quotientSixModThreeEquivZModThree_two :
    quotientSixModThreeEquivZModThree cosetSixTwo = 2 :=
  sorry

/-- The quotient `G / H = Z_6 / 3G` has order `3`. -/
theorem quotientSixModThree_card : Nat.card quotientSixModThree = 3 :=
  sorry

end Ch6

end
