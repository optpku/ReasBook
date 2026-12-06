/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_1_DiceRandomVariables
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Notation_8_3_4_RandomVariableOperation
public import Mathlib.Data.ZMod.Basic

/-!
# Residue random variables on the two-dice sample space

Continuing Example 8.3.1, the residue classes `X' = [X]_6` and `Y' = [Y]_6` of the dice
variables in `ZMod 6`, together with the sum `Z' = X' + Y'` computed in `ZMod 6`, and the shear
map `(a, b) ↦ (a, a + b)` on `ZMod 6 × ZMod 6` that the source invokes for the joint uniformity
of `(X', Z')`. These are the concrete data of Example 8.3.4; the four uniformity claims live in
the source-facing target `Ch8/Example_8_3_4.lean`.
-/

@[expose] public section

open ProbabilityTheory

namespace Dice

/-- The residue class `[a]_6 ∈ ZMod 6` of a die value `a : Fin 6`. -/
def dieResidue : Fin 6 → ZMod 6 := fun a ↦ (faceValueNat a : ZMod 6)

/-- The random variable `X' = [X]_6`, the residue class modulo 6 of the first die. -/
def firstResidue : Space → ZMod 6 := fun p ↦ dieResidue (firstValue p)

/-- The random variable `Y' = [Y]_6`, the residue class modulo 6 of the second die. -/
def secondResidue : Space → ZMod 6 := fun p ↦ dieResidue (secondValue p)

/-- The random variable `Z' = X' + Y'`, the sum in `ZMod 6` of the two residue classes. -/
def residueSum : Space → ZMod 6 := fun p ↦ firstResidue p + secondResidue p

/-- The shear map `(a, b) ↦ (a, a + b)` on `ZMod 6 × ZMod 6`, the surjective homomorphism (in
fact group isomorphism) used for the joint law of `(X', Z')`. -/
def shearMap : ZMod 6 × ZMod 6 → ZMod 6 × ZMod 6 := fun q ↦ (q.1, q.1 + q.2)

/-- Value formula for the residue map: `dieResidue a = (faceValueNat a : ZMod 6)`. -/
@[simp] theorem dieResidue_apply (a : Fin 6) : dieResidue a = (faceValueNat a : ZMod 6) := sorry

/-- Value formula for `X'`: `firstResidue (s, t) = [s]_6`. -/
@[simp] theorem firstResidue_apply (p : Space) : firstResidue p = (faceValueNat p.1 : ZMod 6) := sorry

/-- Value formula for `Y'`: `secondResidue (s, t) = [t]_6`. -/
@[simp] theorem secondResidue_apply (p : Space) : secondResidue p = (faceValueNat p.2 : ZMod 6) := sorry

/-- Value formula for `Z'`: `residueSum (s, t) = [s]_6 + [t]_6` in `ZMod 6`. -/
@[simp] theorem residueSum_apply (p : Space) :
    residueSum p = (faceValueNat p.1 : ZMod 6) + (faceValueNat p.2 : ZMod 6) := sorry

/-- `X'` is the residue map composed with the first die `X`. -/
theorem firstResidue_eq_comp : firstResidue = dieResidue ∘ firstValue := sorry

/-- `Y'` is the residue map composed with the second die `Y`. -/
theorem secondResidue_eq_comp : secondResidue = dieResidue ∘ secondValue := sorry

/-- `Z'` is the pointwise sum of `X'` and `Y'`, i.e. the random-variable operation `X' + Y'`. -/
theorem residueSum_eq_applyRVOp :
    residueSum = applyRVOp (fun a b : ZMod 6 ↦ a + b) firstResidue secondResidue := sorry

/-- Value formula for the shear map: `shearMap (a, b) = (a, a + b)`. -/
@[simp] theorem shearMap_apply (q : ZMod 6 × ZMod 6) :
    shearMap q = (q.1, q.1 + q.2) := sorry

/-- The shear map is the group isomorphism `(a, b) ↦ (a, a + b)` of `ZMod 6 × ZMod 6`. -/
def shearEquiv : ZMod 6 × ZMod 6 ≃+ ZMod 6 × ZMod 6 where
  toFun := shearMap
  invFun := fun q ↦ (q.1, q.2 - q.1)
  left_inv := sorry
  right_inv := sorry
  map_add' := sorry

/-- The equivalence underlying `shearEquiv` is the shear map. -/
theorem shearEquiv_apply (q : ZMod 6 × ZMod 6) : shearEquiv q = (q.1, q.1 + q.2) := sorry

end Dice
