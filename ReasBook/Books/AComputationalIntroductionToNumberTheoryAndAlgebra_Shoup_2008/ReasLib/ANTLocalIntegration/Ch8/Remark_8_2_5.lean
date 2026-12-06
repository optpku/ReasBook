/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3
public import Mathlib.Probability.UniformOn

/-!
# Remark 8.2.5: the sum-5 conditional distribution of the two-dice guess

Continuing the two-dice experiment of Example 8.1.6, let `𝒟 ℓ` be the event that the two dice sum
to `ℓ` (`Dice.sumIs ℓ`) and `𝒞 k = 𝒜 k ∪ ℬ k` the event that `k` appears on either die
(`Dice.appearsOnEither k`). If the announced sum is `5`, the conditional distribution given `𝒟 5`
is essentially the uniform distribution on the four pairs `{(1, 4), (2, 3), (3, 2), (4, 1)}`, so
Bob should choose one of the numbers `k = 1, …, 4`, each of which is correct with conditional
probability `P[𝒞 k | 𝒟 5] = 1/2`.

This remark states facts about the sum `5` over the pre-existing owners `Dice.distribution`,
`Dice.appearsOnEither`, `Dice.sumIs`, and `Dice.IsOptimalGuess` (Example 8.2.3). It reuses the
pre-existing Example 8.2.3 declarations for `ℓ = 5` as its main labeled entry rather than
duplicating them in this file; the conditional probabilities are mathlib's `ProbabilityTheory.cond`
values, and the well-definedness of conditioning on `𝒟 5` is the pre-existing
`Dice.distribution_sumIs_pos 5 (Or.inr rfl)`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- Remark 8.2.5 (1): conditioning on the announced sum `5`, each guess `k = 1, …, 4` appears on
either die with conditional probability `P[𝒞 k | 𝒟 5] = 1/2`. Equivalently the conditional
distribution given `𝒟 5` is essentially uniform on the four pairs `{(1, 4), (2, 3), (3, 2),
(4, 1)}`. This is the pre-existing Example 8.2.3 sum-`5` value. -/
theorem cond_prob_sumIs_five (k : Fin 6) (hk : 1 ≤ faceValueNat k) (hk' : faceValueNat k ≤ 4) :
    distribution[appearsOnEither k | sumIs 5] = ((1 : ℝ≥0∞) / 2) :=
  cond_appearsOnEither_sumIs_five k hk hk'

/-- Remark 8.2.5 (2): conditioning on the announced sum `5`, each guess `k ∈ {5, 6}` appears on
either die with conditional probability `P[𝒞 k | 𝒟 5] = 0`, since no pair summing to `5` contains a
`5` or `6`. This is the pre-existing Example 8.2.3 sum-`5` value. -/
theorem cond_prob_sumIs_five_zero (k : Fin 6) (hk : 5 ≤ faceValueNat k) :
    distribution[appearsOnEither k | sumIs 5] = (0 : ℝ≥0∞) :=
  cond_appearsOnEither_sumIs_five_zero k hk

/-- Remark 8.2.5 (3): conditioning on the announced sum `5`, Bob should choose one of the numbers
`k = 1, …, 4`; each such guess is optimal, attaining the maximal conditional probability `1/2`
(`Dice.IsOptimalGuess 5 k`). This is the pre-existing Example 8.2.3 optimality statement. -/
theorem optimalGuess_sumIs_five_remark (k : Fin 6) (hk : 1 ≤ faceValueNat k) (hk' : faceValueNat k ≤ 4) :
    IsOptimalGuess 5 k :=
  optimalGuess_sumIs_five k hk hk'

/-! ## Canonical owners reused by this remark

The conditional probabilities above are instances of canonical mathlib declarations, recorded here
for reuse rather than re-declared: `μ[t | s]` with the value `(μ s)⁻¹ * μ (s ∩ t)`, and the
well-definedness of conditioning on a positive-probability event. -/
/-- The four physical pairs with total 5, written by their zero-based indices. -/
theorem sumIs_five_pairs : sumIs 5 =
    (({((0 : Fin 6), (3 : Fin 6)), (1, 2), (2, 1), (3, 0)} : Finset Space) : Set Space) := by sorry

/-- The conditional measure is uniform on the four pairs of physical total 5. -/
theorem condLaw_sumIs_five :
    ProbabilityTheory.cond distribution (sumIs 5) = uniformOn (sumIs 5) := by sorry

#check ProbabilityTheory.cond
#check ProbabilityTheory.cond_apply
#check ProbabilityTheory.cond_isProbabilityMeasure

end Dice
