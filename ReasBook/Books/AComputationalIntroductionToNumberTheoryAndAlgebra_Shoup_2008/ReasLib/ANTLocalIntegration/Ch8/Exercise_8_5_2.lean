/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_Walk
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_CoinSteps
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_SignFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_5_2_Growth

/-!
# Exercise 8.5.2: the expected distance of a symmetric random walk is `Θ(√n)`

The source (printed as Exercise 8.31 in §8.5 "Some useful bounds") models a one-dimensional simple
random walk: at each of `n` steps a fair coin is tossed and the walk moves one unit right or one
unit left according to the outcome, and one asks for the expected distance from the starting point
after `n` steps. The model is a mutually independent family `{Y_i}_{i = 1}^{n}` of random variables,
each uniformly distributed over `{-1, 1}`, with `Y := Y_1 + ⋯ + Y_n`; the claim is the two-sided
bound `c₁ * √n ≤ E[|Y|] ≤ c₂ * √n` for some constants `c₁` and `c₂`.

The main entry is stated at the concrete fair-coin walk on `Fin n → Bool` with joint law
`Ch8.fairCoinJointLaw n` and steps `Ch8.fairCoinSignSteps n` (see `Ch8.Exercise_8_5_2_CoinSteps`);
the position after `n` steps is `Ch8.walkSum`, the expected distance
`E[|Y|] = ∫ ω, |walkSum (fairCoinSignSteps n) n ω| ∂(fairCoinJointLaw n)` is
`Ch8.expectedDistance`, and the conclusion is `Ch8.ExpectedDistanceGrowth`. The reusable source
context is the `Prop`-valued class `Ch8.IsUniformSignIidFamily μ Y n` (see
`Ch8.Exercise_8_5_2_SignFamily`), and the companion theorem
`Ch8.expectedDistanceGrowth_of_uniformSigns` records the same bound on any probability space
carrying it. The constants are those of the fixed number of steps `n`, not a single pair valid for
every `n`.

The concrete statements carry `h : IsProbabilityMeasure (fairCoinJointLaw n)` explicitly.
-/

open MeasureTheory ProbabilityTheory

universe u

@[expose] public section

namespace Ch8

/-- The fair-coin model inhabits the source context: under the joint product law
`fairCoinJointLaw n`, the sign steps `fairCoinSignSteps n` are mutually independent, each of the
first `n` is uniformly distributed over `{-1, 1}`, each takes values in `{-1, 1}`, and each is
measurable. The probability-measure hypothesis `h` is an explicit argument. -/
theorem fairCoinSignFamily {n : ℕ} (h : IsProbabilityMeasure (fairCoinJointLaw n)) :
    IsUniformSignIidFamily (fairCoinJointLaw n) (fairCoinSignSteps n) n where
  iIndepFun_steps := sorry
  hasLaw_steps := sorry
  mem_steps := sorry
  measurable_steps := sorry

/-- Exercise 8.5.2. In each step of a random walk a fair coin is tossed and the walk moves one unit
right, or one unit left, depending on the outcome of the coin toss. For `n ≥ 1` independent fair
coin tosses, modeled as the joint product law `fairCoinJointLaw n` on `Fin n → Bool`, the step at
coordinate `i` is `bitSign ω i`, which is `1` or `-1` according to the outcome, and the position
after `n` steps is `Y := ∑ i : Fin n, bitSign ω i`, equal to `walkSum (fairCoinSignSteps n) n ω`.
The expected distance `E[|Y|]` then satisfies `c₁ * √n ≤ E[|Y|] ≤ c₂ * √n` for some positive
constants `c₁` and `c₂` chosen for the fixed number of steps `n`. -/
theorem exercise_8_5_2 (n : ℕ) (hn : 1 ≤ n) (h : IsProbabilityMeasure (fairCoinJointLaw n)) :
    ExpectedDistanceGrowth (fairCoinJointLaw n) (fairCoinSignSteps n) n :=
  expectedDistanceGrowth_of_uniformSigns _ _ n hn (fairCoinSignFamily h)

/-- The same two constants work for every positive number of steps. -/
theorem fairCoinDistance_universalBounds (n : ℕ) (hn : 1 ≤ n)
    (h : IsProbabilityMeasure (fairCoinJointLaw n)) :
    Real.sqrt n / Real.sqrt 3 ≤ expectedDistance (fairCoinJointLaw n) (fairCoinSignSteps n) n ∧
      expectedDistance (fairCoinJointLaw n) (fairCoinSignSteps n) n ≤ Real.sqrt n := by
  exact expectedDistance_uniformSigns_bounds _ _ _ hn (fairCoinSignFamily h)

end Ch8

end
