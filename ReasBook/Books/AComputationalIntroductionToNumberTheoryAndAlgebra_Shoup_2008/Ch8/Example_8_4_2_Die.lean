/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_7_Uniform

/-!
# The single-die value and its parity events

The concrete objects behind Example 8.4.2 (source numbering: Example 8.30). The die sample
space is `Fin 6`, representing the six faces `1, …, 6` through the index `k ↦ k + 1`. The die
value `Dice.dieValue` is the random variable `X` sending the face `k + 1` to the real number
`k + 1`, and `Dice.evenValue` / `Dice.oddValue` are the complementary events
`𝒜 = {X even} = {2, 4, 6}` and `𝒜ᶜ = {X odd} = {1, 3, 5}` (written through their `Fin 6`
indices `{1, 3, 5}` and `{0, 2, 4}`). These are the genuinely reusable single-die primitives of
the example; later Chapter 8 items about a single die may import this module directly.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace Dice

/-- The value `X` of a roll of the die: the random variable sending the roll with index `k`
(`k = 0, …, 5`) to the value `k + 1` of its face, so `X` takes the values `1, …, 6`. -/
def dieValue : Fin 6 → ℝ := fun k ↦ (k : ℝ) + 1

/-- The event `𝒜` that the value of the die is even, `𝒜 = {k | X k is even} = {2, 4, 6}`,
i.e. the rolls with index `1, 3, 5`. -/
def evenValue : Set (Fin 6) := {k | Even ((k : ℕ) + 1)}

/-- The complementary event `𝒜ᶜ` that the value of the die is odd,
`𝒜ᶜ = {k | X k is odd} = {1, 3, 5}`, i.e. the rolls with index `0, 2, 4`. -/
def oddValue : Set (Fin 6) := evenValueᶜ

/-- The value of `dieValue` at a roll `k` is the real number `k + 1`, the value of its face. -/
theorem dieValue_apply (k : Fin 6) : dieValue k = (k : ℝ) + 1 := rfl

/-- Membership in the even-value event `𝒜`: the value `k + 1` of the roll `k` is even. -/
theorem mem_evenValue {k : Fin 6} : k ∈ evenValue ↔ Even ((k : ℕ) + 1) := Iff.rfl

/-- Membership in the odd-value event `𝒜ᶜ`: the value `k + 1` of the roll `k` is not even. -/
theorem mem_oddValue {k : Fin 6} : k ∈ oddValue ↔ ¬ Even ((k : ℕ) + 1) := Iff.rfl

/-- The parity events cover the sample space: `𝒜 ∪ 𝒜ᶜ = Set.univ`. -/
theorem evenValue_union_oddValue : evenValue ∪ oddValue = Set.univ := sorry

/-- The parity events are disjoint: no roll lies in both `𝒜` and `𝒜ᶜ`. -/
theorem evenValue_disjoint_oddValue : Disjoint evenValue oddValue := sorry

/-- The probability of the event `𝒜` that the die is even is `P[𝒜] = 1/2`. -/
theorem oneDie_evenValue : oneDie evenValue = (1 / 2 : ℝ≥0∞) := sorry

/-- The probability of the complementary event `𝒜ᶜ` that the die is odd is `P[𝒜ᶜ] = 1/2`. -/
theorem oneDie_oddValue : oneDie oddValue = (1 / 2 : ℝ≥0∞) := sorry

/-- The conditioning event `𝒜` has positive probability, so `P[· | 𝒜]` is a probability
measure (`ProbabilityTheory.cond_isProbabilityMeasure`). -/
theorem oneDie_evenValue_ne_zero : oneDie evenValue ≠ 0 := sorry

/-- The conditioning event `𝒜ᶜ` has positive probability, so `P[· | 𝒜ᶜ]` is a probability
measure (`ProbabilityTheory.cond_isProbabilityMeasure`). -/
theorem oneDie_oddValue_ne_zero : oneDie oddValue ≠ 0 := sorry

end Dice
