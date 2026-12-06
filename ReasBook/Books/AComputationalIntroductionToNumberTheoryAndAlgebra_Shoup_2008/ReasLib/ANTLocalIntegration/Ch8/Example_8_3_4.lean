/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_4_Residue

/-!
# Example 8.3.4

Continuing Example 8.3.1 (with the two uniform dice), let `X' = [X]_6` and `Y' = [Y]_6` be the
residue classes of the dice values modulo 6, taken in `ZMod 6`, and let `Z' = X' + Y'` with
addition in `ZMod 6`. Each of `X'` and `Y'` is uniformly distributed over `ZMod 6`, the pair
`(X', Y')` is uniformly distributed over `ZMod 6 × ZMod 6`, and so is `(X', Z')`; `Z'` itself is
uniformly distributed over `ZMod 6`. The concrete random variables `Dice.firstResidue`,
`Dice.secondResidue`, `Dice.residueSum` and the shear map `(a, b) ↦ (a, a + b)` live in
`Ch8/Example_8_3_4_Residue.lean`.
-/

open MeasureTheory ProbabilityTheory Dice
open scoped ENNReal

@[expose] public section

namespace Dice

/-- Example 8.3.4 (1): `X' = [X]_6` is uniformly distributed over `ZMod 6`. -/
theorem firstResidue_uniform : IsUniformlyDistributed firstResidue twoDicePMF := sorry

/-- Example 8.3.4 (1): `Y' = [Y]_6` is uniformly distributed over `ZMod 6`. -/
theorem secondResidue_uniform : IsUniformlyDistributed secondResidue twoDicePMF := sorry

/-- Example 8.3.4 (2): the pair `(X', Y')` is uniformly distributed over `ZMod 6 × ZMod 6`. -/
theorem residuePair_uniform :
    IsUniformlyDistributed (pairFamily firstResidue secondResidue) twoDicePMF := sorry

/-- Example 8.3.4 (3): `Z' = X' + Y'`, with addition in `ZMod 6`, is uniformly distributed over
`ZMod 6`. -/
theorem residueSum_uniform : IsUniformlyDistributed residueSum twoDicePMF := sorry

/-- Example 8.3.4 (4): the pair `(X', Z')` is uniformly distributed over `ZMod 6 × ZMod 6`. -/
theorem residuePairSum_uniform :
    IsUniformlyDistributed (pairFamily firstResidue residueSum) twoDicePMF := sorry

end Dice
