/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_2_Atlas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_3

/-!
# Independence and non-independence for the fair single die

Example 8.2.2 (source numbering: Example 8.10) considers the fair single die of Example 8.1
(sample space `Fin 6`, face value `k ↦ k + 1`, distribution `Dice.oneDie`) and the odd-value
event `𝒜 = {1, 3, 5}` (`Dice.oddValue`), together with the events that the value exceeds `2`
(`Dice.greaterThanTwo`, `𝒷 = {3, 4, 5, 6}`) and exceeds `3` (`Dice.greaterThanThree`,
`C = {4, 5, 6}`).

The source values `P[𝒜] = 1/2`, `P[𝒷] = 2/3` and `P[𝒜 ∩ 𝒷] = 1/3` are the existing theorems
`Dice.oneDie_oddValue`, `Dice.oneDie_greaterThanTwo` and
`Dice.oneDie_oddValue_and_greaterThanTwo`; the new numerical claims `P[C] = 1/2`
and
`P[𝒜 ∩ C] = 1/6` are stated here. The example concludes that `𝒜` and `𝒷` are independent
(independence factorization `1/3 = (1/2) · (2/3)`), with
`P[𝒜 | 𝒷] = (1/3)/(2/3) = 1/2 = P[𝒜]`, while `𝒜`
and `C` are not independent, since `1/6 ≠ 1/4 = (1/2) · (1/2)`, with
`P[𝒜 | C] = (1/6)/(1/2) = 1/3 ≠ P[𝒜]`. Independence is the canonical
`ProbabilityTheory.IndepSet`; conditional probabilities are `ProbabilityTheory.PMF.condProb`,
applied to the mass function `Dice.oneDie.toPMF` of the die measure.
-/

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal

@[expose] public section

namespace Dice

/-- Example 8.2.2: the event `C = {4, 5, 6}` that the die exceeds `3` has probability
`P[C] = 1/2`. The unconditional probabilities of the example, in the source's notation, are
`P[𝒜] = 1/2` (`Dice.oneDie_oddValue`), `P[𝒷] = 2/3` (`Dice.oneDie_greaterThanTwo`) and
`P[𝒜 ∩ 𝒷] = 1/3` (`Dice.oneDie_oddValue_and_greaterThanTwo`); this is the analogue for `C`. -/
theorem oneDie_greaterThanThree : oneDie (greaterThanThree : Set (Fin 6)) = (1 / 2 : ℝ≥0∞) :=
  sorry

/-- Example 8.2.2: the event `C = {4, 5, 6}` has positive probability `P[C] = 1/2 ≠ 0`, so it
can serve as the conditioning event for the conditional probability `P[𝒜 | C]`. -/
theorem oneDie_greaterThanThree_ne_zero :
    oneDie (greaterThanThree : Set (Fin 6)) ≠ 0 := sorry

/-- Example 8.2.2: the source event `𝒷 = {3, 4, 5, 6}` has positive probability
`P[𝒷] = 2/3 ≠ 0`, supplying the conditioning hypothesis for `P[𝒜 | 𝒷]`. -/
theorem oneDie_greaterThanTwo_ne_zero :
    oneDie (greaterThanTwo : Set (Fin 6)) ≠ 0 := sorry

/-- Example 8.2.2: the event `𝒜 ∩ C = {5}` that the die has an odd value exceeding `3` has
probability `P[𝒜 ∩ C] = 1/6`. -/
theorem oneDie_oddValue_and_greaterThanThree :
    oneDie (oddValue ∩ (greaterThanThree : Set (Fin 6))) = (1 / 6 : ℝ≥0∞) := sorry

/-- Example 8.2.2: the odd-value event `𝒜 = {1, 3, 5}` and the event `𝒷 = {3, 4, 5, 6}` that the
die exceeds `2` are independent: `P[𝒜 ∩ 𝒷] = P[𝒜] · P[𝒷]`, i.e. `1/3 = (1/2) · (2/3)`. -/
theorem oneDie_oddValue_independent_greaterThanTwo :
    ProbabilityTheory.IndepSet oddValue (greaterThanTwo : Set (Fin 6)) oneDie := sorry

/-- Example 8.2.2: the odd-value event `𝒜 = {1, 3, 5}` and the event `C = {4, 5, 6}` that the
die exceeds `3` are not independent: `P[𝒜 ∩ C] = 1/6 ≠ 1/4 = P[𝒜] · P[C]`. -/
theorem oneDie_oddValue_not_independent_greaterThanThree :
    ¬ ProbabilityTheory.IndepSet oddValue (greaterThanThree : Set (Fin 6)) oneDie := sorry

/-- Example 8.2.2: the conditional probability of an odd value given that the die exceeds `2` is
`P[𝒜 | 𝒷] = P[𝒜 ∩ 𝒷] / P[𝒷] = (1/3)/(2/3) = 1/2 = P[𝒜]`, stated as the Definition 8.2.2 value
`PMF.condProb (Dice.oneDie.toPMF) 𝒜 𝒷 hB` under the positive-mass hypothesis `hB`; the
probability `oneDie (greaterThanTwo : Set (Fin 6)) ≠ 0` supplies `hB` through
`Dice.oneDie_toPMF_toMeasure_apply`. -/
theorem oneDie_oddValue_cond_greaterThanTwo
    (hB : (Dice.oneDie.toPMF).toMeasure (greaterThanTwo : Set (Fin 6)) ≠ 0) :
    ProbabilityTheory.PMF.condProb (Dice.oneDie.toPMF) oddValue
        (greaterThanTwo : Set (Fin 6)) hB
      = (1 / 2 : ℝ≥0∞) := sorry

/-- Example 8.2.2: the conditional probability of an odd value given that the die exceeds `3` is
`P[𝒜 | C] = P[𝒜 ∩ C] / P[C] = (1/6)/(1/2) = 1/3`, which differs from `P[𝒜] = 1/2`; stated as
the Definition 8.2.2 value `PMF.condProb (Dice.oneDie.toPMF) 𝒜 C hC` under the positive-mass
hypothesis `hC`; the probability `oneDie (greaterThanThree : Set (Fin 6)) ≠ 0` supplies `hC`
through `Dice.oneDie_toPMF_toMeasure_apply`. -/
theorem oneDie_oddValue_cond_greaterThanThree
    (hC : (Dice.oneDie.toPMF).toMeasure (greaterThanThree : Set (Fin 6)) ≠ 0) :
    ProbabilityTheory.PMF.condProb (Dice.oneDie.toPMF) oddValue
        (greaterThanThree : Set (Fin 6)) hC
      = (1 / 3 : ℝ≥0∞) := sorry

/-- Example 8.2.2: `1/3 ≠ 1/2`, so after learning that the die exceeds `3` the conditional
probability of an odd value differs from `P[𝒜]`: `P[𝒜 | C] = 1/3 ≠ P[𝒜]` (source-level
inequality, under the positive-mass hypothesis `hC`). -/
theorem oneDie_oddValue_cond_greaterThanThree_ne
    (hC : (Dice.oneDie.toPMF).toMeasure (greaterThanThree : Set (Fin 6)) ≠ 0) :
    1 / 3 ≠ oneDie oddValue := sorry

end Dice
