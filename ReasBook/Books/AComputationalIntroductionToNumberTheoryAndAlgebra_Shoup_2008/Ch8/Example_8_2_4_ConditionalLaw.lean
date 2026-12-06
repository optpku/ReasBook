/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_2_3_Sums
public import Mathlib.Probability.UniformOn

/-!
# The two-dice conditional law given the sum `4`

The concrete conditional distribution `P(· | 𝒟 4)` of Example 8.2.4: the law of the two-dice
experiment conditioned on the event `𝒟 4 = Dice.sumIs 4` that the dice sum to `4`. It is the
normalized restriction `(P 𝒟 4)⁻¹ • P.restrict 𝒟 4` of the uniform two-dice distribution, so it
is supported on the three pairs `(1, 3)`, `(2, 2)`, `(3, 1)` and is uniform on them.

The conditional law and its support/density API are reusable finite-probability primitives (for
instance for later conditioning-on-a-sum items), so they live in this directly importable module;
the source-facing numerical results of the example stay in `Ch8/Example_8_2_4.lean`.
-/

open MeasureTheory ProbabilityTheory Measure
open scoped ProbabilityTheory ENNReal

@[expose] public section

namespace Dice

/-- The three outcomes on which the two dice sum to `4`: the source's displayed set
`{(1, 3), (2, 2), (3, 1)}`. -/
def sumFourPairs : Finset Space :=
  {((0 : Fin 6), (2 : Fin 6)), ((1 : Fin 6), (1 : Fin 6)), ((2 : Fin 6), (0 : Fin 6))}

/-- Membership in the explicit pair set `Dice.sumFourPairs`. -/
theorem mem_sumFourPairs {p : Space} :
    p ∈ sumFourPairs ↔ p = ((0 : Fin 6), (2 : Fin 6)) ∨ p = ((1 : Fin 6), (1 : Fin 6)) ∨
      p = ((2 : Fin 6), (0 : Fin 6)) := sorry

/-- The explicit pair set `Dice.sumFourPairs` is exactly the sum event `𝒟 4`. -/
theorem coe_sumFourPairs : (sumFourPairs : Set Space) = sumIs 4 := sorry

/-- The sum event `𝒟 4` has `3` elements: the pairs `(1, 3)`, `(2, 2)`, `(3, 1)`. -/
theorem sumFourPairs_card : sumFourPairs.card = 3 := sorry

/-- The sum event `𝒟 4` is nonempty, hence has positive probability under the uniform two-dice
distribution. -/
theorem sumIs_four_ne_zero : distribution (sumIs 4) ≠ (0 : ℝ≥0∞) := sorry

/-- The conditional distribution `P(· | 𝒟 4)` of the two-dice experiment given that the sum is
`4`: the normalization `(P 𝒟 4)⁻¹ • P.restrict 𝒟 4` of the uniform two-dice distribution to the
sum event. Its point masses are `P{ω | 𝒟 4}`, so `condGivenSumFour {p} = P{p} / P 𝒟 4`. -/
noncomputable def condGivenSumFour : Measure Space :=
  (distribution (sumIs 4))⁻¹ • distribution.restrict (sumIs 4)

/-- Specification of `Dice.condGivenSumFour` as the normalized restriction of the uniform
two-dice distribution to `𝒟 4`. -/
theorem condGivenSumFour_def :
    condGivenSumFour = (distribution (sumIs 4))⁻¹ • distribution.restrict (sumIs 4) := sorry

/-- The conditional distribution `P(· | 𝒟 4)` is a probability measure. -/
instance isProbabilityMeasure_condGivenSumFour : IsProbabilityMeasure condGivenSumFour := sorry

/-- `Dice.condGivenSumFour` is the canonical mathlib conditional measure `distribution[· | 𝒟 4]`
restricted to `𝒟 4`, i.e. `P[s | 𝒟 4] = (P 𝒟 4)⁻¹ * P (s ∩ 𝒟 4)`. -/
theorem condGivenSumFour_apply (s : Set Space) :
    condGivenSumFour s = (distribution (sumIs 4))⁻¹ * distribution (sumIs 4 ∩ s) := sorry

/-- The conditional distribution assigns probability `0` to every outcome outside `𝒟 4`. -/
theorem condGivenSumFour_apply_eq_zero_of_not_mem_sumFour (p : Space) (hp : p ∉ sumIs 4) :
    condGivenSumFour {p} = (0 : ℝ≥0∞) := sorry

/-- The conditional distribution `P(· | 𝒟 4)` is supported on `𝒟 4`. -/
theorem condGivenSumFour_restrict : condGivenSumFour.restrict (sumIs 4) = condGivenSumFour := sorry

/-- The conditioning event has conditional probability `1`: `P[𝒟 4 | 𝒟 4] = 1`. -/
theorem condGivenSumFour_apply_sumFour : condGivenSumFour (sumIs 4) = 1 := sorry

/-- On `𝒟 4` the conditional mass of an outcome is the density `P{p} / P 𝒟 4`. -/
theorem condGivenSumFour_apply_sumFour_of_mem (p : Space) (hp : p ∈ sumIs 4) :
    condGivenSumFour {p} = (distribution (sumIs 4))⁻¹ * distribution {p} := sorry

/-- The conditional distribution `P(· | 𝒟 4)` is the uniform distribution on the three sum-`4`
pairs, i.e. on `𝒟 4` itself. -/
theorem condGivenSumFour_eq_uniformOn_sumFour :
    condGivenSumFour = uniformOn (sumIs 4) := sorry

/-- Uniform ratio form: the conditional probability of a finite event `s` is `#s / 3` whenever
`s ⊆ 𝒟 4`. -/
theorem condGivenSumFour_apply_card (s : Set Space) (hs : s.Finite) (hsub : s ⊆ sumIs 4) :
    condGivenSumFour s = (s.ncard : ℝ≥0∞) / 3 := sorry

/-- Uniform ratio form for explicit finite events: the conditional probability of a finset `s` is
`#s / 3` whenever `s ⊆ 𝒟 4`. -/
theorem condGivenSumFour_apply_coe_finset (s : Finset Space)
    (hsub : (s : Set Space) ⊆ sumIs 4) :
    condGivenSumFour (s : Set Space) = (s.card : ℝ≥0∞) / 3 := sorry

end Dice
