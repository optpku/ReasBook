/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Mean absolute bound by the square root of the second moment

On a probability space, for a real random variable `X` with finite second moment
(`MemLp X 2 μ`), the mean absolute value is bounded by the square root of the second moment:
`∫ ω, |X ω| ∂μ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ)`.

This is the Hölder inequality `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg` applied with
`f ω = |X ω|`, `g ≡ 1`, and conjugate exponents `p = q = 1` (`(1 : ℝ).HolderConjugate 1`),
together with `∫ ω, (1 : ℝ) ∂μ = 1` for a probability measure. It is the reusable core of
Exercise 8.4.1 and is kept in a separate module for direct downstream import.
-/

universe u

open MeasureTheory

public section

/-- For a real random variable `X` on a probability space `(Ω, μ)` with finite second moment,
`∫ ω, |X ω| ∂μ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ)`. -/
theorem expectation_abs_le_sqrt_expectation_sq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω| ∂μ) ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := sorry

/-- The square root of the second moment of `X` is the `(1 / 2 : ℝ)` power of the second moment,
`Real.sqrt (∫ ω, X ω ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) ^ (1 / 2 : ℝ)`. -/
theorem sqrt_expectation_sq_eq_rpow {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    Real.sqrt (∫ ω, X ω ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) ^ (1 / 2 : ℝ) := sorry

end
