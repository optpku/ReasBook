/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Remark 8.4.4: trivial observations about expectation

The source (§8.4 "Expectation and variance") records three elementary facts about the expectation
`E[X]` in the finite discrete setting, where `E[X] = ∑_ω X(ω) P(ω)`. Following the section's
measure-theoretic representation (as in `Ch8/Exercise_8_4_1.lean` and `Ch8/Remark_8_12_2.lean`),
the distribution of a real-valued random variable is a probability measure `μ` on the sample space
`Ω` (`MeasureTheory.Measure Ω` with the class fact `MeasureTheory.IsProbabilityMeasure μ`) and the
expectation `E[X]` is the Bochner integral `∫ ω, X ω ∂μ`.

The three observations are kept as three atomic clauses, each a special case of an existing mathlib
Bochner-integral owner:

1. If `X` is the constant random variable `fun _ ↦ c`, then `E[X] = E[c] = c`, i.e.
   `∫ _ω, c ∂μ = c` for a probability measure `μ` — the collapse of `MeasureTheory.integral_const`
   under `μ univ = 1`.
2. If `X ≥ Y` pointwise, then `E[X] ≥ E[Y]` — the monotonicity owner
   `MeasureTheory.integral_mono` (equivalently `MeasureTheory.integral_mono_of_nonneg`).
3. If `X > Y` pointwise, then `E[X] > E[Y]` — strict positivity of the integral of the pointwise
   positive difference `X - Y`, resting on
   `MeasureTheory.integral_pos_iff_support_of_nonneg_ae` together with integrability of `X - Y`.

The general mathlib owners behind the three clauses are more general or differently layered than
the source observations, so they are exposed only for reuse in the trailing `#check` block rather
than re-declared.
-/

universe u

open MeasureTheory

public section

/-- Remark 8.4.4 (1). Let `X : Ω → ℝ` be a real-valued random variable on a probability space
`(Ω, μ)` that is constant, equal to `c` (`X(ω) = c` for every `ω`). Then the expectation of `X`
equals the expectation of the constant `c`, and both equal `c`: `E[X] = E[c] = c`, i.e.
`∫ _ω : Ω, c ∂μ = c`. -/
theorem expectation_const {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (c : ℝ) : ∫ _ω : Ω, c ∂μ = c := sorry

/-- Remark 8.4.4 (2). Let `X, Y : Ω → ℝ` be real-valued random variables on a probability space
`(Ω, μ)` that are integrable and satisfy `X ≥ Y` pointwise (`X(ω) ≥ Y(ω)` for every `ω`). Then the
expectations are ordered the same way: `E[X] ≥ E[Y]`, i.e.
`∫ ω, X ω ∂μ ≥ ∫ ω, Y ω ∂μ`. -/
theorem expectation_mono {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : X ≤ Y) :
    ∫ ω, X ω ∂μ ≤ ∫ ω, Y ω ∂μ := sorry

/-- Remark 8.4.4 (3). Let `X, Y : Ω → ℝ` be real-valued random variables on a probability space
`(Ω, μ)` that are integrable and satisfy `X > Y` pointwise (`X(ω) > Y(ω)` for every `ω`). Then the
expectations are strictly ordered: `E[X] > E[Y]`, i.e. `∫ ω, X ω ∂μ < ∫ ω, Y ω ∂μ`. -/
theorem expectation_lt_of_lt {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ) (hXY : ∀ ω, X ω < Y ω) :
    ∫ ω, X ω ∂μ < ∫ ω, Y ω ∂μ := sorry

end

-- Remark 8.4.4 canonical reuse: `MeasureTheory.integral_const` is the owner behind clause (1)
-- (`∫ _ω, c ∂μ = μ.real univ • c`, which collapses to `c` under `μ univ = 1`);
-- `MeasureTheory.integral_mono` (or `MeasureTheory.integral_mono_of_nonneg`) is the monotonicity
-- owner behind clause (2); `MeasureTheory.integral_pos_iff_support_of_nonneg_ae` is the strict
-- positivity owner underlying clause (3), with `MeasureTheory.Integrable.sub` supplying
-- integrability of the difference `X - Y`. These owners are more general than the source
-- observations, so they are exposed here only for reuse rather than re-declared.
#check @MeasureTheory.integral_const
#check @MeasureTheory.integral_mono
#check @MeasureTheory.integral_mono_of_nonneg
#check @MeasureTheory.integral_pos_iff_support_of_nonneg_ae
#check @MeasureTheory.Integrable.sub
