/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Theorem 8.5.2: Chebyshev's inequality

The source (numbered Theorem 8.23 there) states Chebyshev's inequality: for a real-valued random
variable `X` with mean `μ := E[X]` and variance `v := Var[X]`, we have for every `α > 0`

  `P[|X - μ| ≥ α] ≤ v / α²`.

In measure-theoretic terms `μ` is a probability measure on the sample space `Ω`, the probability
`P[|X - μ| ≥ α]` is `μ.real {ω | α ≤ |X ω - μ₀|}`, and `v` is the real variance
`variance X μ`.
Mathlib already owns the canonical finite-measure inequality in `ℝ≥0∞`
(`ProbabilityTheory.meas_ge_le_variance_div_sq`); the source-faithful real-valued presentation is
kept as the labeled main entry below.
-/

universe u

open MeasureTheory ProbabilityTheory

/-- Theorem 8.5.2. **Chebyshev's inequality.** Let `X : Ω → ℝ` be a real-valued random
variable on a probability space `(Ω, μ)` with finite second moment (`MemLp X 2 μ`). Let
`μ₀ := E[X] = ∫ X ∂μ` and `v := Var[X] = variance X μ`. Then for every real `α > 0`,

  `P[|X - μ₀| ≥ α] ≤ v / α²`,

i.e. `μ.real {ω | α ≤ |X ω - μ₀|} ≤ v / α ^ 2`. This is the real-valued reading of
mathlib's canonical measure-theoretic Chebyshev inequality
`ProbabilityTheory.meas_ge_le_variance_div_sq`. -/
public theorem meas_ge_le_variance_div_sq_of_probability {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {μ₀ v : ℝ}
    (hμ : μ₀ = ∫ ω, X ω ∂μ) (hν : v = variance X μ) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | α ≤ |X ω - μ₀|} ≤ v / α ^ 2 := by
      subst μ₀
      subst v
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ProbabilityTheory.meas_ge_le_variance_div_sq hX hα)
      simpa only [MeasureTheory.Measure.real, ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg X μ) (sq_nonneg α))] using h

/-
The canonical owner of the measure-theoretic Chebyshev bound, recorded for reuse only: it
states the `ℝ≥0∞`-valued inequality for a finite measure. The source-facing real-valued
statement above is the `ProbabilityTheory.variance` and `MeasureTheory.Measure.real` reading.
-/
#check @ProbabilityTheory.meas_ge_le_variance_div_sq
#check @ProbabilityTheory.variance
#check @MeasureTheory.Measure.real
