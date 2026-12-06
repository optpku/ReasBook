/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_4_2_Die
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_4_Events

/-!
# Events of the fair single die and their probabilities

This module records the concrete events of Example 8.1.4 (source numbering: Example 8.4), over
the fair single die of Example 8.1, whose sample space is `Fin 6` with face value `k ↦ k + 1`
and distribution `Dice.oneDie`. The odd-value event `𝒜 = {1, 3, 5}` is the existing
`Dice.oddValue`; the event `𝒷 = {3, 4, 5, 6}` that the value exceeds `2` is `Dice.greaterThanTwo`,
and the event `𝒜 ∪ 𝒷 = {1, 3, 4, 5, 6}` is `Dice.oddOrGreaterThanTwo`, both owned by
`Ch8/Example_8_1_4_Events.lean`.
The five probabilities recorded in the source are stated as atomic theorems. Clause (1),
`P[𝒜] = 1/2`, is the existing `Dice.oneDie_oddValue` of `Ch8/Example_8_4_2_Die.lean`; the
remaining clauses (2)–(5) are stated here.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace Dice

/-- The event `𝒜 ∪ 𝒷` of Example 8.1.4 is the union of the odd-value event `Dice.oddValue`
`𝒜 = {1, 3, 5}` and the greater-than-two event `Dice.greaterThanTwo` `𝒷 = {3, 4, 5, 6}`, i.e.
the faces `{1, 3, 4, 5, 6}`, which is `Dice.oddOrGreaterThanTwo`. -/
theorem oddOrGreaterThanTwo_eq :
    (oddOrGreaterThanTwo : Set (Fin 6))
      = (oddValue ∪ (greaterThanTwo : Set (Fin 6))) := sorry

/-- Clause (2): `Dice.oneDie_greaterThanTwo`, the event `𝒷 = {3, 4, 5, 6}` that the die has a
value greater than `2` has probability `P[𝒷] = 2/3`. See `Example 8.1.4 (2)`. -/
theorem oneDie_greaterThanTwo : oneDie (greaterThanTwo : Set (Fin 6)) = (2 / 3 : ℝ≥0∞) := sorry

/-- Clause (3): `Dice.oneDie_atMostTwo`, the event `𝒷̄ = {1, 2}` that the die has a value at
most `2` has probability `P[𝒷̄] = 1/3`. See `Example 8.1.4 (3)`. -/
theorem oneDie_atMostTwo : oneDie (greaterThanTwo : Set (Fin 6))ᶜ = (1 / 3 : ℝ≥0∞) := sorry

/-- Clause (4): `Dice.oneDie_oddValue_or_greaterThanTwo`, the event
`𝒜 ∪ 𝒷 = {1, 3, 4, 5, 6}`, named `Dice.oddOrGreaterThanTwo`, that the die has an odd value or
a value exceeding `2` has probability `P[𝒜 ∪ 𝒷] = 5/6`.
See `Example 8.1.4 (4)`. -/
theorem oneDie_oddValue_or_greaterThanTwo :
    oneDie (oddOrGreaterThanTwo : Set (Fin 6)) = (5 / 6 : ℝ≥0∞) := sorry

/-- Clause (5): `Dice.oneDie_oddValue_and_greaterThanTwo`, the event `𝒜 ∩ 𝒷 = {3, 5}` that the
die has an odd value exceeding `2` has probability `P[𝒜 ∩ 𝒷] = 1/3`.
In index form the intersection is `{2, 4}`, i.e. the faces `{3, 5}`.
See `Example 8.1.4 (5)`. -/
theorem oneDie_oddValue_and_greaterThanTwo :
    oneDie (oddValue ∩ (greaterThanTwo : Set (Fin 6))) = (1 / 3 : ℝ≥0∞) := sorry

end Dice
