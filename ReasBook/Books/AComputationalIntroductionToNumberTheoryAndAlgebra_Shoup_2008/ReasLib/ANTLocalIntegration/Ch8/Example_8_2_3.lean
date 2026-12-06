/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3_Sums

/-!
# Example 8.2.3: conditioning the two-dice guess on the sum

Source numbering: Example 8.11 (orchestrator label `Example 8.2.3`). In the two-dice experiment of
Example 8.1.6, Alice tells Bob the sum `ℓ` of the two dice before he guesses a value appearing on
either die. Writing `𝒟 ℓ` for the event that the sum is `ℓ` and `𝒞 k = 𝒜 k ∪ ℬ k` for the event
that `k` appears on either die, Bob compares the conditional probabilities `P[𝒞 k | 𝒟 ℓ]`.

Conditioning on `𝒟 4` (the three pairs `(1, 3)`, `(2, 2)`, `(3, 1)`) gives
`P[𝒞 1 | 𝒟 4] = 2/3` and `P[𝒞 3 | 𝒟 4] = 2/3` (see `cond_appearsOnEither_sumIs_four_one`,
`cond_appearsOnEither_sumIs_four_three`, and the combined optimality/value statement
`optimalGuess_sumIs_four_apply`), `P[𝒞 2 | 𝒟 4] = 1/3`, and `P[𝒞 k | 𝒟 4] = 0` for
`k = 4, 5, 6`; so for sum `4` the best guesses are `1` and `3`, each correct with probability `2/3`.
Conditioning on `𝒟 5` (the four pairs `(1, 4)`, `(2, 3)`, `(3, 2)`, `(4, 1)`) gives
`P[𝒞 k | 𝒟 5] = 1/2` for `k = 1, …, 4` (and `0` for `k = 5, 6`); so for sum `5` Bob may choose any
of `k = 1, …, 4`.

The conditional probabilities are mathlib's `ProbabilityTheory.cond` values
`Dice.distribution[𝒞 k | 𝒟 ℓ]` over the fixed two-dice distribution `Dice.distribution`; the sum
event `𝒟 ℓ` is `Dice.sumIs ℓ` from `Ch8.Example_8_2_3_Sums`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- A guessed value `k` is optimal for the announced sum `ℓ` if no other guess `j` has a larger
conditional probability of appearing on either die, i.e. `P[𝒞 j | 𝒟 ℓ] ≤ P[𝒞 k | 𝒟 ℓ]` for every
`j`. This is the "best strategy" of Example 8.2.3 for a fixed sum. -/
def IsOptimalGuess (ℓ : ℕ) (k : Fin 6) : Prop :=
  ∀ j : Fin 6,
    distribution[appearsOnEither j | sumIs ℓ] ≤ distribution[appearsOnEither k | sumIs ℓ]

/-- Example 8.2.3 (1): conditioning on the sum being `4`, the conditional probability that the
guess `1` appears on either die is `2/3`. -/
theorem cond_appearsOnEither_sumIs_four_one :
    distribution[appearsOnEither 0 | sumIs 4] = ((2 : ℝ≥0∞) / 3) := sorry

/-- Example 8.2.3 (2): conditioning on the sum being `4`, the conditional probability that the
guess `2` appears on either die is `1/3`. -/
theorem cond_appearsOnEither_sumIs_four_two :
    distribution[appearsOnEither 1 | sumIs 4] = ((1 : ℝ≥0∞) / 3) := sorry

/-- Example 8.2.3 (3): conditioning on the sum being `4`, the conditional probability that the
guess `3` appears on either die is `2/3`. -/
theorem cond_appearsOnEither_sumIs_four_three :
    distribution[appearsOnEither 2 | sumIs 4] = ((2 : ℝ≥0∞) / 3) := sorry

/-- Example 8.2.3 (4): conditioning on the sum being `4`, any guess `k` with `4 ≤ k` (i.e.
`k = 4, 5, 6`) appears on either die with conditional probability `0`, since no pair sums to `4`
with a `4`, `5`, or `6`. -/
theorem cond_appearsOnEither_sumIs_four_zero (k : Fin 6) (hk : 4 ≤ faceValueNat k) :
    distribution[appearsOnEither k | sumIs 4] = (0 : ℝ≥0∞) := sorry

/-- Example 8.2.3 (5): when the sum is `4`, each of the tied guesses `1` and `3` is optimal, i.e.
`IsOptimalGuess 4 k`; this states that `1` and `3` are optimal, not that they are the only optimal
guesses. -/
theorem optimalGuess_sumIs_four (k : Fin 6) (hk : k = 0 ∨ k = 2) : IsOptimalGuess 4 k := sorry

/-- Example 8.2.3 (6): when the sum is `4`, the tied optimal guesses `1` and `3` are each correct
with the maximal conditional probability `P[𝒞 k | 𝒟 4] = 2/3`. -/
theorem optimalGuess_sumIs_four_apply (k : Fin 6) (hk : k = 0 ∨ k = 2) :
    distribution[appearsOnEither k | sumIs 4] = ((2 : ℝ≥0∞) / 3) := sorry

/-- Example 8.2.3 (7): conditioning on the sum being `5`, the guess `k ∈ {1, …, 4}` appears on
either die with conditional probability `1/2`. -/
theorem cond_appearsOnEither_sumIs_five (k : Fin 6) (hk : 1 ≤ faceValueNat k) (hk' : faceValueNat k ≤ 4) :
    distribution[appearsOnEither k | sumIs 5] = ((1 : ℝ≥0∞) / 2) := sorry

/-- Example 8.2.3 (8): conditioning on the sum being `5`, any guess `k ∈ {5, 6}` appears on either
die with conditional probability `0`, since no pair summing to `5` contains a `5` or `6`. -/
theorem cond_appearsOnEither_sumIs_five_zero (k : Fin 6) (hk : 5 ≤ faceValueNat k) :
    distribution[appearsOnEither k | sumIs 5] = (0 : ℝ≥0∞) := sorry

/-- Example 8.2.3 (9): when the sum is `5`, each of `k = 1, …, 4` is an optimal guess
(`IsOptimalGuess 5 k`). -/
theorem optimalGuess_sumIs_five (k : Fin 6) (hk : 1 ≤ faceValueNat k) (hk' : faceValueNat k ≤ 4) :
    IsOptimalGuess 5 k := sorry

/-- Example 8.2.3 (10): when the sum is `5`, each optimal guess `k = 1, …, 4` attains the maximal
conditional probability `P[𝒞 k | 𝒟 5] = 1/2`. -/
theorem optimalGuess_sumIs_five_apply (k : Fin 6) (hk : 1 ≤ faceValueNat k) (hk' : faceValueNat k ≤ 4) :
    distribution[appearsOnEither k | sumIs 5] = ((1 : ℝ≥0∞) / 2) := sorry

/-! ## Canonical owners reused by this example

The conditional probabilities above are instances of canonical mathlib declarations, recorded here
for reuse rather than re-declared: `μ[t | s]` with the value `(μ s)⁻¹ * μ (s ∩ t)` and the uniform
value `#t / #s` on finite sets. -/
/-- Exactly physical faces 1 and 3 are optimal given total 4. -/
theorem optimalGuess_sumIs_four_iff (k : Fin 6) :
    IsOptimalGuess 4 k ↔ faceValueNat k = 1 ∨ faceValueNat k = 3 := by sorry

/-- Exactly the four physical faces 1 through 4 are optimal given total 5. -/
theorem optimalGuess_sumIs_five_iff (k : Fin 6) :
    IsOptimalGuess 5 k ↔ faceValueNat k ≤ 4 := by sorry

#check ProbabilityTheory.cond
#check ProbabilityTheory.cond_apply
#check ProbabilityTheory.cond_isProbabilityMeasure
#check ProbabilityTheory.uniformOn
#check ProbabilityTheory.uniformOn_apply_finset

end Dice
