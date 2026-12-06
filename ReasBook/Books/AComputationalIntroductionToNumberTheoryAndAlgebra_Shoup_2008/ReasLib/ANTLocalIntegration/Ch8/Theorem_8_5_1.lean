/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Theorem 8.5.1: Markov's inequality

The source (numbered Theorem 8.22 there) states Markov's inequality: if a random variable `X` takes
only non-negative real values, then for every `α > 0`

  `P[X ≥ α] ≤ E[X] / α`.

In measure-theoretic terms the distribution of `X` is a probability measure `μ` on the sample space
`Ω` (`MeasureTheory.Measure Ω` with the class fact `MeasureTheory.IsProbabilityMeasure μ`), the
event `[X ≥ α]` is the set `{ω | α ≤ X ω}` with probability `μ.real {ω | α ≤ X ω}`, and the
expectation `E[X]` is the Bochner integral `∫ ω, X ω ∂μ`, which is a finite real number under the
integrability side condition `MeasureTheory.MemLp X 1 μ`.

Mathlib already owns the fully general form of this inequality over an arbitrary measure and with
`ℝ≥0∞` coefficients: `MeasureTheory.meas_ge_le_lintegral_div`. Because that canonical owner uses the
Lebesgue integral `∫⁻` and `ℝ≥0∞` values rather than the source's real Bochner expectation and real
`α`, the source-faithful real-valued presentation is kept as the labeled main entry below, and the
canonical owner is recorded in the labeled `#check` reuse block.
-/

universe u

open MeasureTheory

public section

/-- Theorem 8.5.1 (1). Let `X : Ω → ℝ` be a non-negative real-valued random
variable on a probability space `(Ω, μ)` that is integrable (`MemLp X 1 μ`, so that `E[X] = ∫ X ∂μ`
is a finite real number). Then for every real `α > 0`, `P[X ≥ α] ≤ E[X] / α`, i.e.
`μ.real {ω | α ≤ X ω} ≤ (∫ ω, X ω ∂μ) / α`. -/
theorem meas_ge_le_lintegral_div_ofReal {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    (hXint : MemLp X 1 μ) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | α ≤ X ω} ≤ (∫ ω, X ω ∂μ) / α := by
      apply (le_div_iff₀ hα).2
      simpa only [mul_comm] using
        MeasureTheory.mul_meas_ge_le_integral_of_nonneg hX0 (memLp_one_iff_integrable.mp hXint) α

/-
Theorem 8.5.1 (2). The source's inequality `P[X ≥ α] ≤ E[X] / α` is the real-valued reading of
mathlib's canonical measure-theoretic Markov inequality. `MeasureTheory.meas_ge_le_lintegral_div`
states the general `ℝ≥0∞` form `μ {x | ε ≤ f x} ≤ (∫⁻ a, f a ∂μ) / ε` for an arbitrary measure `μ`
and `f : α → ℝ≥0∞` with `AEMeasurable f μ`, `ε ≠ 0`, `ε ≠ ∞`; the equivalent multiplied form is
`MeasureTheory.mul_meas_ge_le_lintegral₀`, and `MeasureTheory.mul_meas_ge_le_lintegral` is its
`Measurable`-strength variant. `MeasureTheory.Measure.real` turns the measure of the event
`{ω | α ≤ X ω}` into the real number `P[X ≥ α]` used by the source-facing statement above. These
canonical declarations are more general than the source, so they are exposed here only for reuse
rather than re-declared.
-/
#check @MeasureTheory.meas_ge_le_lintegral_div
#check @MeasureTheory.mul_meas_ge_le_lintegral₀
#check @MeasureTheory.mul_meas_ge_le_lintegral
#check @MeasureTheory.Measure.real

end
