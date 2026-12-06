/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7_Uniform

/-!
# Events of the fair single die with value greater than two

The event `𝒷 = {3, 4, 5, 6}` of Example 8.1.4 (source numbering: Example 8.4) for the fair
single die of Example 8.1 on the sample space `Fin 6` with face value `k ↦ k + 1`, together
with the events `𝒜 ∪ 𝒷 = {1, 3, 4, 5, 6}` and their membership and complement characterizations. This module is independent of the
source-facing Example 8.1.4 file so that later die computations can import the event directly.
-/

@[expose] public section

namespace Dice

/-- The event `𝒷` that the value of the die is greater than `2`, `𝒷 = {3, 4, 5, 6}`, written
through the `Fin 6` indices `k ↦ k + 1` of the faces as the finset `{2, 3, 4, 5}`. -/
def greaterThanTwo : Finset (Fin 6) := {2, 3, 4, 5}

/-- Example 8.1.4 – the concrete events of the fair single die `Fin 6` with distribution
`Dice.oneDie` and face value `k ↦ k + 1`. The odd-value event `𝒜 = {1, 3, 5}` is
`Dice.oddValue`; `𝒷 = {3, 4, 5, 6}` is `greaterThanTwo`; and `𝒜 ∪ 𝒷 = {1, 3, 4, 5, 6}` is
`oddOrGreaterThanTwo`, below. The probability clauses are the atomic theorems in
`Ch8/Example_8_1_4.lean` and `Dice.oneDie_oddValue`. -/
def oddOrGreaterThanTwo : Finset (Fin 6) := {0, 2, 3, 4, 5}

/-- Membership in the event `𝒷`: the roll `k` has face value `k + 1` greater than `2`, i.e.
`2 < (k : ℕ) + 1`. This identifies the index set `{2, 3, 4, 5}` with the faces `{3, 4, 5, 6}`. -/
theorem mem_greaterThanTwo (k : Fin 6) : k ∈ greaterThanTwo ↔ 2 < (k : ℕ) + 1 := sorry

/-- Membership in the event `𝒜 ∪ 𝒷`: the roll `k` has a face value `k + 1` that is odd or
greater than `2`. -/
theorem mem_oddOrGreaterThanTwo (k : Fin 6) :
    k ∈ oddOrGreaterThanTwo ↔ Odd ((k : ℕ) + 1) ∨ 2 < (k : ℕ) + 1 := sorry

/-- The event `𝒷` is the finset of `Fin 6` indices `{2, 3, 4, 5}`, corresponding to the faces
`{3, 4, 5, 6}`. -/
theorem greaterThanTwo_eq : greaterThanTwo = ({2, 3, 4, 5} : Finset (Fin 6)) := sorry

/-- The complement `𝒷̄` of the event `𝒷` is the event of rolls with value at most `2`,
`𝒷̄ = {1, 2}`, i.e. the `Fin 6` indices `{0, 1}` whose faces are `{1, 2}`. -/
theorem greaterThanTwo_compl :
    (greaterThanTwo : Set (Fin 6))ᶜ = (({0, 1} : Finset (Fin 6)) : Set (Fin 6)) := sorry

end Dice
