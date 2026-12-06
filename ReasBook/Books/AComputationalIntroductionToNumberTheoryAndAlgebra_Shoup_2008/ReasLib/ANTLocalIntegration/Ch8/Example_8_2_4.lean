/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_4_ConditionalLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3_Sums
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_6_Dice

/-!
# Example 8.2.4: the conditional distribution given the sum `4`

Source numbering: Example 8.2.4 (orchestrator label `Example 8.2.4`). In the two-dice experiment,
let `𝒟 ℓ` be the event that the sum is `ℓ` (`Dice.sumIs ℓ`) and `𝒞 k` the event that `k` appears
on at least one die (`Dice.appearsOnEither k`). Conditioning on `𝒟 4`, the conditional
distribution is the uniform distribution on `{(1, 3), (2, 2), (3, 1)}` (`Dice.sumFourPairs`), as
stated by `Dice.condGivenSumFour_eq_uniformOn_sumFour` (reusable core in
`Ch8.Example_8_2_4_ConditionalLaw`, restated here at the source-facing layer). The numbers `1` and
`3` each appear in two of these three pairs, while `2` appears in one, so
`P[𝒞 1 | 𝒟 4] = P[𝒞 3 | 𝒟 4] = 2/3`.

The conditional law itself is the owner `Dice.condGivenSumFour`; the two source-displayed
probabilities and the uniformity of the conditional law are stated here as the labeled, flat
source-facing declarations.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- Example 8.2.4 (1): conditioning the two-dice experiment on the event `𝒟 4` that the sum is
`4`, the conditional probability that `1` appears on at least one die is `2/3`, since `1` occurs in
two of the three pairs `(1, 3)`, `(2, 2)`, `(3, 1)`. -/
theorem condGivenSumFour_appearsOnEither_one :
    condGivenSumFour (appearsOnEither 0) = ((2 : ℝ≥0∞) / 3) := sorry

/-- Example 8.2.4 (2): conditioning the two-dice experiment on the event `𝒟 4` that the sum is
`4`, the conditional probability that `3` appears on at least one die is `2/3`, since `3` occurs in
two of the three pairs `(1, 3)`, `(2, 2)`, `(3, 1)`. -/
theorem condGivenSumFour_appearsOnEither_three :
    condGivenSumFour (appearsOnEither 2) = ((2 : ℝ≥0∞) / 3) := sorry

/-- Example 8.2.4 (3): conditioning the two-dice experiment on the event `𝒟 4` that the sum is
`4`, the conditional distribution is the uniform distribution on `𝒟 4`, i.e. on the three pairs
`(1, 3)`, `(2, 2)`, `(3, 1)` (`Dice.sumFourPairs`). -/
theorem condGivenSumFour_eq_uniformOn_sumFour' :
    condGivenSumFour = uniformOn (sumIs 4) := sorry

end Dice
