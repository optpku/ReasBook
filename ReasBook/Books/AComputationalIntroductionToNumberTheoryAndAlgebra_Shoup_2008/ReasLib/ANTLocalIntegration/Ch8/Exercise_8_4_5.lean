/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Exercise 8.4.5: `E[XY] ≤ c E[X]` for `0 ≤ X`, `0 ≤ Y ≤ c`

The source (printed as Exercise 8.21 in §8.4 "Expectation and variance") asks: if `X` and `Y`
take non-negative real values and `Y ≤ c` for some constant `c`, then `E[XY] ≤ c E[X]`.

In measure-theoretic terms the distribution is a probability measure `μ` on the sample space `Ω`
(`MeasureTheory.Measure Ω` with the class fact `MeasureTheory.IsProbabilityMeasure μ`), and the
expectation `E[·]` is the Bochner integral `∫ ω, · ∂μ`. The hypotheses read
`0 ≤ᵐ[μ] X`, `0 ≤ᵐ[μ] Y`, `Y ≤ᵐ[μ] fun _ ↦ c`, together with the necessary side condition
`0 ≤ c`. The finiteness side condition making the two expectations real numbers is placed on the
dominating function `c X` as `Integrable (fun ω ↦ c * X ω) μ` (weaker than `Integrable X μ`);
when `c > 0` it is recovered from `Integrable X μ` via `MeasureTheory.Integrable.const_mul`.

The engine is the a.e. monotonicity of the Bochner integral
`MeasureTheory.integral_mono_of_nonneg`, combined with the pointwise/algebraic domination
`X ω * Y ω ≤ c * X ω` (from `0 ≤ X ω` and `Y ω ≤ c`) and the pull-out identity
`MeasureTheory.integral_mul_const`. Both canonical owners are more general than the source
statement and are exposed below only for reuse.
-/

universe u

open MeasureTheory

public section

namespace MeasureTheory

/-- Exercise 8.4.5 (source Exercise 8.21). Let `X, Y : Ω → ℝ` be non-negative random variables on
a probability space `(Ω, μ)` with `0 ≤ c` and `Y ≤ c` almost everywhere, and suppose the
dominating function `c X` is integrable. Then `E[XY] ≤ c E[X]`, i.e.
`∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, X ω ∂μ`. -/
theorem integral_mul_le_const_mul_integral_of_nonneg_of_le_const {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {c : ℝ}
    (hX0 : 0 ≤ᵐ[μ] X) (hY0 : 0 ≤ᵐ[μ] Y) (hYc : Y ≤ᵐ[μ] fun _ ↦ c) (hc : 0 ≤ c)
    (hint : Integrable (fun ω ↦ c * X ω) μ) :
    ∫ ω, X ω * Y ω ∂μ ≤ c * ∫ ω, X ω ∂μ := sorry

/-- Pointwise domination underlying the expectation bound of the exercise: for a non-negative `X`
and `Y ≤ c` with `0 ≤ c`, the product `X Y` is dominated by `c X` almost everywhere.
This is the a.e. engine of the main exercise bound. -/
theorem mul_le_const_mul_ae_of_nonneg_of_le_const {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c : ℝ} (hX0 : 0 ≤ᵐ[μ] X) (hY0 : 0 ≤ᵐ[μ] Y)
    (hYc : Y ≤ᵐ[μ] fun _ ↦ c) (hc : 0 ≤ c) :
    (fun ω ↦ X ω * Y ω) ≤ᵐ[μ] fun ω ↦ c * X ω := sorry

end MeasureTheory

end

/-! ## Canonical-reuse anchors (mathlib owners stronger than the source statement) -/

#check @MeasureTheory.integral_mono_of_nonneg
#check @MeasureTheory.integral_mul_const
#check @MeasureTheory.integral_mono_ae
#check @MeasureTheory.Integrable
