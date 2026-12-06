/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_4_2_Die
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_4_Events
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# The events of the fair single die whose value exceeds three

The event `C = {4, 5, 6}` of Example 8.2.2 (source numbering: Example 8.10) for the fair
single die of Example 8.1, on the sample space `Fin 6` with face value `k ↦ k + 1`, together
with the intersection `𝒜 ∩ C = {5}` with the odd-value event `Dice.oddValue` of
`Ch8/Example_8_4_2_Die.lean`. The patterns are those of the greater-than-two event and its
intersection with `Dice.oddValue` in `Ch8/Example_8_1_4_Events.lean`. These are the genuinely
reusable event primitives of the example; later die items may import this module directly.
-/

@[expose] public section

namespace Dice

/-- The event `C` that the value of the die exceeds `3`, `C = {4, 5, 6}`, written through the
`Fin 6` indices `k ↦ k + 1` of the faces as the finset `{3, 4, 5}`. -/
def greaterThanThree : Finset (Fin 6) := {3, 4, 5}

/-- Membership in the event `C`: the roll `k` has face value `k + 1` greater than `3`, i.e.
`3 < (k : ℕ) + 1`. This identifies the index set `{3, 4, 5}` with the faces `{4, 5, 6}`. -/
theorem mem_greaterThanThree (k : Fin 6) : k ∈ greaterThanThree ↔ 3 < (k : ℕ) + 1 := sorry

/-- The event `𝒜 ∩ C` that the die has an odd value exceeding `3`, i.e. the face `5`, written as
the `Fin 6` index `{4}`. -/
def oddValue_and_greaterThanThree : Finset (Fin 6) := {4}

/-- Membership in the event `𝒜 ∩ C`: the roll `k` has an odd face value `k + 1` exceeding `3`. -/
theorem mem_oddValue_and_greaterThanThree (k : Fin 6) :
    k ∈ oddValue_and_greaterThanThree ↔ Odd ((k : ℕ) + 1) ∧ 3 < (k : ℕ) + 1 := sorry

/-- Helper identification: the finset `𝒜 ∩ C` is the intersection of the odd-value event and the
event that the value exceeds `3`. -/
theorem oddValue_and_greaterThanThree_eq :
    (oddValue_and_greaterThanThree : Set (Fin 6))
      = oddValue ∩ (greaterThanThree : Set (Fin 6)) := sorry

/-- Helper bridge: the measure underlying the mass function `Dice.oneDie.toPMF` agrees with the
die measure `Dice.oneDie` on every event, so a positive-mass hypothesis for
`PMF.condProb (Dice.oneDie.toPMF)` can be supplied from a nonzero probability of `Dice.oneDie`. -/
theorem oneDie_toPMF_toMeasure_apply (s : Set (Fin 6)) :
    (oneDie.toPMF).toMeasure s = oneDie s := sorry

end Dice
