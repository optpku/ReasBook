/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_2_1_TotalProbability

/-!
# Example 8.12: optimal guessing after learning the sum

For a known sum Bob guesses the physical face 1 when the sum is at most 7,
and the physical face 6 otherwise. A face can occur in at most two ordered
pairs of a given sum. The rule reaches two except at the two extreme sums,
where it reaches the unique pair. The total winning probability is 5/9.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- The printed rule, in the zero-based `Fin 6` encoding. -/
def exampleSumGuess (ℓ : ℕ) : Fin 6 := if ℓ ≤ 7 then 0 else 5

theorem exampleSumGuess_apply (ℓ : ℕ) :
    exampleSumGuess ℓ = if ℓ ≤ 7 then 0 else 5 := rfl

/-- The optimal strategy is exactly the printed rule. -/
def exampleStrategy (ℓ : ℕ) : Fin 6 := exampleSumGuess ℓ

theorem exampleStrategy_apply (ℓ : ℕ) :
    exampleStrategy ℓ = exampleSumGuess ℓ := rfl

/-- Bob wins when the face selected using the observed sum appears. -/
def exampleWin : Set Space :=
  {p | p ∈ appearsOnEither (exampleStrategy (faceTotal p))}

theorem mem_exampleWin (p : Space) :
    p ∈ exampleWin ↔ p ∈ appearsOnEither (exampleStrategy (faceTotal p)) := Iff.rfl

def sumGuessWin : Set Space :=
  {p | p ∈ appearsOnEither (exampleSumGuess (faceTotal p))}

theorem optimalGuess_two (k : Fin 6) (hk : k = 0) : IsOptimalGuess 2 k := by sorry

theorem optimalGuess_twelve (k : Fin 6) (hk : k = 5) : IsOptimalGuess 12 k := by sorry

theorem exists_optimal_beta (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hℓ' : ℓ ≤ 11) :
    ∃ β : Fin 6, IsOptimalGuess ℓ β := by sorry

theorem sumRule_optimal (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hℓ' : ℓ ≤ 11) :
    IsOptimalGuess ℓ (exampleSumGuess ℓ) := by sorry

theorem optimalGuess_three_one (k : Fin 6) (hk : k = 0 ∨ k = 1) :
    IsOptimalGuess 3 k := by sorry

theorem optimalGuess_eleven (k : Fin 6) (hk : k = 4 ∨ k = 5) :
    IsOptimalGuess 11 k := by sorry

theorem sumIs_three_card : (sumIs 3).ncard = 2 := by sorry

theorem sumIs_eleven_card : (sumIs 11).ncard = 2 := by sorry

theorem strategy_optimal (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓ' : ℓ ≤ 12) :
    IsOptimalGuess ℓ (exampleStrategy ℓ) := by sorry

theorem prob_win_rule_totalProbability :
    distribution exampleWin =
      ∑ ℓ ∈ Finset.Icc 2 12, distribution[exampleWin | sumIs ℓ] * distribution (sumIs ℓ) := by sorry

theorem prob_win_strategy_each_sum (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓ' : ℓ ≤ 12) :
    distribution[exampleWin | sumIs ℓ] * distribution (sumIs ℓ) =
      if ℓ = 2 ∨ ℓ = 12 then ((1 : ℝ≥0∞) / 36) else ((1 : ℝ≥0∞) / 18) := by sorry

theorem prob_win_rule_sum_eq :
    (∑ ℓ ∈ Finset.Icc 2 12,
        if ℓ = 2 ∨ ℓ = 12 then ((1 : ℝ≥0∞) / 36) else ((1 : ℝ≥0∞) / 18)) =
      (10 : ℝ≥0∞) / 18 := by sorry

theorem prob_win_rule : distribution exampleWin = (10 : ℝ≥0∞) / 18 := by sorry

theorem prob_win_rule_real : ENNReal.toReal (distribution exampleWin) = (5 : ℝ) / 9 := by sorry

/-- The finite set of ordered pairs of total `ℓ` on which face `k` is present. -/
def sumGuessPairs (ℓ : ℕ) (k : Fin 6) : Finset Space :=
  Finset.univ.filter fun p : Space ↦ faceTotal p = ℓ ∧ (p.1 = k ∨ p.2 = k)

theorem sumGuessPairs_card_le_two (ℓ : ℕ) (k : Fin 6) :
    (sumGuessPairs ℓ k).card ≤ 2 := by sorry

theorem sumRulePairs_card_extreme (ℓ : ℕ) (hℓ : ℓ = 2 ∨ ℓ = 12) :
    (sumGuessPairs ℓ (exampleSumGuess ℓ)).card = 1 := by sorry

theorem sumRulePairs_card_interior (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hℓ' : ℓ ≤ 11) :
    (sumGuessPairs ℓ (exampleSumGuess ℓ)).card = 2 := by sorry

theorem sumRulePairs_card_three : (sumGuessPairs 3 (exampleSumGuess 3)).card = 2 := by sorry

theorem sumRulePairs_card_eleven : (sumGuessPairs 11 (exampleSumGuess 11)).card = 2 := by sorry

theorem exists_sharedValue_card_two (ℓ : ℕ) (hℓ : ℓ = 3 ∨ ℓ = 11) :
    ∃ β : Fin 6, (sumGuessPairs ℓ β).card = 2 := by sorry

theorem exampleStrategyPairs_card (ℓ : ℕ) (hℓ : 3 ≤ ℓ) (hℓ' : ℓ ≤ 11) :
    (sumGuessPairs ℓ (exampleStrategy ℓ)).card = 2 := by sorry

theorem exampleStrategyPairs_card_extreme (ℓ : ℕ) (hℓ : ℓ = 2 ∨ ℓ = 12) :
    (sumGuessPairs ℓ (exampleStrategy ℓ)).card = 1 := by sorry

theorem prob_win_sumGuess_each_sum (ℓ : ℕ) (hℓ : 2 ≤ ℓ) (hℓ' : ℓ ≤ 12) :
    distribution[sumGuessWin | sumIs ℓ] * distribution (sumIs ℓ) =
      if ℓ = 2 ∨ ℓ = 12 then ((1 : ℝ≥0∞) / 36) else ((1 : ℝ≥0∞) / 18) := by
  exact prob_win_strategy_each_sum ℓ hℓ hℓ'

end Dice
