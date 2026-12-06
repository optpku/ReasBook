/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_1_MeanAbsBound

/-!
# Exercise 8.4.1: the mean of a real random variable is bounded by its `L¹` and `L²` size

The source (printed as Exercise 8.20 in §8.4 "Expectation and variance") states that for a
real-valued random variable `X`

  `|∫ ω, X ω ∂μ| ≤ ∫ ω, |X ω| ∂μ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ)`.

In measure-theoretic terms the distribution of `X` is a probability measure `μ` on the sample
space `Ω` (`IsProbabilityMeasure μ`), the expectation is the Bochner integral `∫ ω, X ω ∂μ`,
and the second moment is `∫ ω, X ω ^ 2 ∂μ`. The finiteness side condition `MemLp X 2 μ` records
that the second moment is finite, which gives a.e. strong measurability of `X` together with the
integrability of `X`, `|X|` and `X ^ 2` used by both inequalities.

The two halves of the chain are kept as atomic clauses `(1)` and `(2)`: the first is the canonical
absolute-value bound for the Bochner integral, the second is the `MemLp X 1 μ`/`MemLp X 2 μ`
comparison on a probability space, provided by the foundation module
`Ch8.Exercise_8_4_1_MeanAbsBound`. The more general canonical owners are exposed only for reuse in
the trailing `#check` block.
-/

universe u

open MeasureTheory

public section

/-- Exercise 8.4.1 (1). Let `X : Ω → ℝ` be a real-valued random variable on a probability space
`(Ω, μ)` whose second moment is finite (`MemLp X 2 μ`). Then the absolute value of the expectation
`∫ ω, X ω ∂μ` is bounded by the integral of `|X|`:
`|∫ ω, X ω ∂μ| ≤ ∫ ω, |X ω| ∂μ`. -/
theorem abs_integral_le_integral_abs_of_probability {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    |∫ ω, X ω ∂μ| ≤ ∫ ω, |X ω| ∂μ := sorry

/-- Exercise 8.4.1 (2). Let `X : Ω → ℝ` be a real-valued random variable on a probability space
`(Ω, μ)` whose second moment is finite (`MemLp X 2 μ`). Then the integral of `|X|` is bounded by
the square root of the second moment:
`∫ ω, |X ω| ∂μ ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ)`. This is the `MemLp X 1 μ`/`MemLp X 2 μ`
comparison for a probability measure. -/
theorem expectation_abs_le_sqrt_expectation_sq_of_probability {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (∫ ω, |X ω| ∂μ) ≤ Real.sqrt (∫ ω, X ω ^ 2 ∂μ) := sorry

end

-- Exercise 8.4.1 canonical reuse: `MeasureTheory.abs_integral_le_integral_abs` is the canonical
-- owner of clause (1) for an arbitrary measure; `MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg`
-- is the Hölder inequality that yields clause (2) on a probability space by taking `f ω = |X ω|`,
-- `g ≡ 1`, and `p = q = 1` (`(1 : ℝ).HolderConjugate 1`); `MeasureTheory.MemLp` supplies the
-- finiteness side condition of both clauses, and `MeasureTheory.Integrable` is the underlying
-- integrability notion. These owners are more general than the source, so they are exposed here
-- only for reuse rather than re-declared. The source chain is recovered by `le_trans` of clauses
-- (1) and (2).
#check @MeasureTheory.abs_integral_le_integral_abs
#check @MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
#check @MeasureTheory.MemLp
#check @MeasureTheory.Integrable
