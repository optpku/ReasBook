/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.Expectation

/-!
# Exercise 8.4.2: bounding `E[XY]` by a constant multiple of `E[X]`

The source (printed as Exercise 8.21 in §8.4 "Expectation and variance") states: suppose `X` and `Y`
take non-negative real values and `Y ≤ c` for some constant `c`; then `E[XY] ≤ c E[X]`.

The reusable statement is owned by `MeasureTheory.integral_mul_le_const_mul_integral_of_ae_le` in
`ReasLib/Probability/Expectation.lean`; this file records the instantiation to a probability
measure.
-/

universe u

open MeasureTheory

public section

/- Exercise 8.4.2 (source: EXERCISE 8.21). On a probability space, almost everywhere
non-negative real random variables `X`, `Y` with `Y ≤ c` satisfy
`∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, X ω ∂μ`, because the finite-measure inequality of
`ReasLib/Probability/Expectation.lean` applies. -/
#check (MeasureTheory.integral_mul_le_const_mul_integral_of_ae_le :
  ∀ {Ω : Type u}, ∀ [MeasurableSpace Ω], ∀ {μ : Measure Ω}, ∀ [IsProbabilityMeasure μ],
    ∀ {X Y : Ω → ℝ}, ∀ {c : ℝ}, 0 ≤ᵐ[μ] X → 0 ≤ᵐ[μ] Y → Y ≤ᵐ[μ] (fun _ ↦ c) →
    Integrable X μ → Integrable (fun ω ↦ X ω * Y ω) μ →
    ∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, X ω ∂μ)

end
