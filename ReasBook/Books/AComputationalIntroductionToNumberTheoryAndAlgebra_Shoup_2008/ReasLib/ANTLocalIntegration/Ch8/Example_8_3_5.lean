/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_2

/-!
# Example 8.3.5

With `Z' = X' + Y'` the sum of the two residue dice of Example 8.3.4 in `ZMod 6`, the source
claims that `Z'` is uniformly distributed over `ZMod 6` (the map `(a, b) ↦ a + b` being a
surjective group homomorphism) and that the pair `(X', Z')` is uniformly distributed over
`ZMod 6 × ZMod 6` (the shear map `(a, b) ↦ (a, a + b)` being a group isomorphism). The concrete
data `Dice.residueSum`, `Dice.shearMap` and `Dice.shearEquiv` live in
`Ch8/Example_8_3_4_Residue.lean`.

The passage also recalls Definition 8.3.5 (conditional distribution), Definition 8.3.6
(independence), and the conditional-probability characterization of independence. Those notions
are already owned by `ProbabilityTheory.condDist`, `ProbabilityTheory.IndepFun`, and
`ProbabilityTheory.indepFun_iff_condDist_eq`, and appear below only as block-comment `#check`
reuse pointers.
-/

open MeasureTheory ProbabilityTheory Dice
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-
Example 8.3.5 (1): `Z' = X' + Y'`, with addition in `ZMod 6`, is uniformly distributed over
`ZMod 6`; the map `(a, b) ↦ a + b` is a surjective group homomorphism. The law is owned by
`Dice.residueSum_uniform` in `Ch8/Example_8_3_4.lean`.
-/
#check (@Dice.residueSum_uniform)

/-
Example 8.3.5 (2): the pair `(X', Z')` is uniformly distributed over `ZMod 6 × ZMod 6`; the
shear map `(a, b) ↦ (a, a + b)` is a group isomorphism. The law is owned by
`Dice.residuePairSum_uniform` in `Ch8/Example_8_3_4.lean`.
-/
#check (@Dice.residuePairSum_uniform)

end Dice

/-
Example 8.3.5: conditional distribution — the conditional distribution of `X` given an event
`B` of nonzero probability is owned by `ProbabilityTheory.condDist`, defined as `P[X = s | B]`.
-/
#check (@ProbabilityTheory.condDist)

/-
Example 8.3.5: independence — two random variables are independent exactly when all their point
events are independent, mirroring the source's defining formula.
-/
#check (@ProbabilityTheory.indepFun_iff_forall_rvEvent_inter)

/-
Example 8.3.5: independence — the distribution of the pair is (essentially) the product of the
two distributions; the measurability hypotheses are explicit binders.
-/
#check ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map

/-
Example 8.3.5: independence — uniform-pair special case: for `X` uniformly distributed over `S`
and `Y` uniformly distributed over `T`, independence is equivalent to `(X, Y)` being uniformly
distributed over `S × T`.
-/
#check ProbabilityTheory.indepFun_iff_uniform_of_fintype

/-
Example 8.3.5: independence — conditional-probability characterization: independence is
equivalent to the conditional distribution of `X` given `Y = t` agreeing with the distribution
of `X` for every value `t` of nonzero probability.
-/
#check ProbabilityTheory.indepFun_iff_condDist_eq

namespace Dice

/-- The printed Example 8.20 uses the actual physical sums of two fair dice. -/
theorem first_and_second_faces_independent :
    IndepFun firstValue secondValue twoDicePMF.toMeasure := by sorry

theorem first_face_given_sum_four (k : Fin 6) :
    twoDicePMF.toMeasure[rvEvent firstValue k | rvEvent dieSum 4] =
      if faceValueNat k ≤ 3 then (1 : ℝ≥0∞) / 3 else 0 := by sorry

theorem sum_given_first_face_one (u : ℤ) :
    twoDicePMF.toMeasure[rvEvent dieSum u | rvEvent firstValue 0] =
      if 2 ≤ u ∧ u ≤ 7 then (1 : ℝ≥0∞) / 6 else 0 := by sorry

theorem first_face_and_total_dependent :
    ¬ IndepFun firstValue dieSum twoDicePMF.toMeasure := by sorry

theorem first_residue_independent_of_other_face_and_residue_sum :
    IndepFun firstResidue secondResidue twoDicePMF.toMeasure ∧
      IndepFun firstResidue residueSum twoDicePMF.toMeasure := by sorry

end Dice
