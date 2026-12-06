/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3

/-!
# Remark 8.2.4: the sum-4 optimal guesses and their probability

In the two-dice experiment of Example 8.1.6, Alice announces the sum of the two dice before Bob
guesses a value. When the announced sum is `4`, Bob's best strategy is to guess either `1` or `3`,
and either guess is correct with conditional probability `2/3`.

This remark restates that conclusion over the pre-existing owners `Dice.IsOptimalGuess`,
`Dice.appearsOnEither`, and `Dice.sumIs`; the conditional probabilities are mathlib's
`ProbabilityTheory.cond` values.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- Remark 8.2.4 (1): if the announced sum is `4`, then each of the guesses `k = 1` and `k = 3` is
a best strategy, i.e. `P[𝒞 k | 𝒟 4]` is maximal among all guesses `j`. -/
theorem optimalGuess_sumIs_four_prob (k : Fin 6) (hk : k = 0 ∨ k = 2) :
    IsOptimalGuess 4 k := optimalGuess_sumIs_four k hk

/-- Remark 8.2.4 (2): if the announced sum is `4`, then each of the guesses `k = 1` and `k = 3` is
correct with conditional probability `P[𝒞 k | 𝒟 4] = 2/3`. -/
theorem cond_prob_sumIs_four_guess (k : Fin 6) (hk : k = 0 ∨ k = 2) :
    distribution[appearsOnEither k | sumIs 4] = ((2 : ℝ≥0∞) / 3) :=
  optimalGuess_sumIs_four_apply k hk

/-! ## Canonical owners reused by this remark -/
#check IsOptimalGuess
#check cond_appearsOnEither_sumIs_four_one
#check cond_appearsOnEither_sumIs_four_three
#check optimalGuess_sumIs_four
#check optimalGuess_sumIs_four_apply
#check ProbabilityTheory.cond
#check ProbabilityTheory.cond_apply

end Dice
