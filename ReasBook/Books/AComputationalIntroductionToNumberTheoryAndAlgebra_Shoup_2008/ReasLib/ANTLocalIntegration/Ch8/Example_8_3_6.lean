/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_4_Residue
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_6
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Example 8.3.6 (source Example 8.21): residue dice are pairwise but not mutually independent

Returning to the residue dice `X' = [X]_6`, `Y' = [Y]_6` and `Z' = X' + Y'` of Example 8.3.4
on the uniform two-dice space `Dice.Space` with law `Dice.twoDicePMF`, the family
`(X', Y', Z')`, enumerated as `Dice.residueFamily : Fin 3 → Space → ZMod 6`, is pairwise
independent but not mutually independent. The witness is the zero event: the intersection of
`X' = [0]_6`, `Y' = [0]_6` and `Z' = [0]_6` has probability `1/6^2`, while the product of the
three marginal probabilities is `1/6^3`.
-/

open MeasureTheory ProbabilityTheory Dice
open scoped ENNReal

@[expose] public section

namespace Dice

/-- The family `(X', Y', Z')` of Example 8.3.6 indexed by `Fin 3`: the entry `0` is
`X' = firstResidue`, the entry `1` is `Y' = secondResidue`, and the entry `2` is
`Z' = residueSum = X' + Y'`. -/
def residueFamily : Fin 3 → Space → ZMod 6
  | 0 => firstResidue
  | 1 => secondResidue
  | 2 => residueSum

/-- The first member of `residueFamily` is `X' = [X]_6`. -/
theorem residueFamily_zero : residueFamily 0 = firstResidue := sorry

/-- The second member of `residueFamily` is `Y' = [Y]_6`. -/
theorem residueFamily_one : residueFamily 1 = secondResidue := sorry

/-- The third member of `residueFamily` is `Z' = X' + Y'`. -/
theorem residueFamily_two : residueFamily 2 = residueSum := sorry

/-- Example 8.3.6 (1): the residue dice `X', Y', Z'` are pairwise independent: for distinct
`i j : Fin 3` the random variables `residueFamily i` and `residueFamily j` are independent under
the uniform two-dice law `twoDicePMF.toMeasure`, i.e. `IndepFun (residueFamily i)
(residueFamily j) twoDicePMF.toMeasure`. -/
theorem example_8_3_6_pairwiseIndep (i j : Fin 3) (hij : i ≠ j) :
    IndepFun (residueFamily i) (residueFamily j) twoDicePMF.toMeasure := sorry

/-- Example 8.3.6 (2): the triple zero event has probability `1/6^2`, i.e.
`P[(X' = [0]_6) ∩ (Y' = [0]_6) ∩ (Z' = [0]_6)] = 1/6^2`, jointly determined by the single
atom `(0, 0)` of the two-dice space. -/
theorem example_8_3_6_jointLaw_zero_triple :
    twoDicePMF.toMeasure
        (rvEvent firstResidue (0 : ZMod 6) ∩ rvEvent secondResidue (0 : ZMod 6) ∩
          rvEvent residueSum (0 : ZMod 6)) = (1 : ℝ≥0∞) / 6 ^ 2 := sorry

/-- Example 8.3.6 (3): the product of the marginal zero probabilities is `1/6^3`,
`P[X' = [0]_6] · P[Y' = [0]_6] · P[Z' = [0]_6] = 1/6^3`. -/
theorem example_8_3_6_marginalProduct_zero_triple :
    twoDicePMF.toMeasure (rvEvent firstResidue (0 : ZMod 6)) *
        twoDicePMF.toMeasure (rvEvent secondResidue (0 : ZMod 6)) *
        twoDicePMF.toMeasure (rvEvent residueSum (0 : ZMod 6)) = (1 : ℝ≥0∞) / 6 ^ 3 := sorry

/-- Example 8.3.6 (4): the family `(X', Y', Z')` of residue dice is not mutually independent,
`¬ iIndepFun residueFamily twoDicePMF.toMeasure`. -/
theorem example_8_3_6_not_iIndepFun :
    ¬ iIndepFun residueFamily twoDicePMF.toMeasure := sorry

end Dice
