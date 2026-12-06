/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3

/-!
# Remark 8.2.3: the sum-4 conditional values for the two-dice guess

Continuing the two-dice experiment of Example 8.1.6, let `𝒟 ℓ` be the event that the two dice sum
to `ℓ` (`Dice.sumIs ℓ`) and `𝒞 k = 𝒜 k ∪ ℬ k` the event that `k` appears on either die
(`Dice.appearsOnEither k`). Conditioning on the announced sum `4`, one has
`P[𝒞 2 | 𝒟 4] = 1/3`, while the guesses `k = 4, 5, 6` never appear on a pair summing to `4`, so
`P[𝒞 4 | 𝒟 4] = P[𝒞 5 | 𝒟 4] = P[𝒞 6 | 𝒟 4] = 0`.

This remark restates the relevant sum-`4` values of Example 8.2.3 over the pre-existing owners
`Dice.distribution`, `Dice.appearsOnEither`, and `Dice.sumIs`; the conditional probabilities are
mathlib's `ProbabilityTheory.cond` values.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- Remark 8.2.3 (1): conditioning on the announced sum `4`, the guess `2` appears on either die
with conditional probability `P[𝒞 2 | 𝒟 4] = 1/3`. This is the pre-existing Example 8.2.3
sum-`4` value. -/
theorem cond_prob_sumIs_four_two :
    distribution[appearsOnEither 1 | sumIs 4] = ((1 : ℝ≥0∞) / 3) :=
  cond_appearsOnEither_sumIs_four_two

/-- Remark 8.2.3 (2): conditioning on the announced sum `4`, any guess `k ∈ {4, 5, 6}` satisfies
`P[𝒞 k | 𝒟 4] = 0`, since no pair summing to `4` contains a `4`, `5`, or `6`. This is the
pre-existing Example 8.2.3 sum-`4` zero clause. -/
theorem cond_prob_sumIs_four_zero (k : Fin 6) (hk : 4 ≤ faceValueNat k) :
    distribution[appearsOnEither k | sumIs 4] = (0 : ℝ≥0∞) :=
  cond_appearsOnEither_sumIs_four_zero k hk

/-! ## Canonical owners reused by this remark

The conditional probabilities above are instances of canonical mathlib declarations, recorded here
for reuse rather than re-declared: `μ[t | s]` with the value `(μ s)⁻¹ * μ (s ∩ t)`. -/
#check ProbabilityTheory.cond
#check ProbabilityTheory.cond_apply

end Dice
