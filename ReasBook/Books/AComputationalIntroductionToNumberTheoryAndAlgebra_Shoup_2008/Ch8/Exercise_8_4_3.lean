/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.Moments.ZeroOneVariance

/-!
# Exercise 8.4.3: a `0/1`-valued random variable has variance at most `1/4`

The source (Exercise 8.22) asks: if `X` is a `0/1`-valued random variable, then
`Var[X] ≤ 1/4`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

/- Exercise 8.4.3: a `0/1`-valued random variable `X` — one whose values lie in `{0, 1}` almost
everywhere — has variance at most `1/4`: `Var[X] ≤ 1/4`. -/
#check (ProbabilityTheory.variance_zero_one_le_quarter :
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ},
      (∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) → AEMeasurable X μ → Var[X; μ] ≤ 1 / 4)

end
