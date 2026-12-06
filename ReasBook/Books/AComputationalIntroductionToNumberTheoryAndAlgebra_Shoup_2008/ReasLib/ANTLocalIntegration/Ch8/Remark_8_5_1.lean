/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_5_2

/-!
# Remark 8.5.1: knowing the variance improves on Markov's bound

The source (following Theorem 8.22, Markov's inequality, and preceding Theorem 8.23, Chebyshev's
inequality) observes that Markov's inequality may be the only available bound when nothing about the
distribution of `X` beyond `E[X]` is known, but that knowing `Var[X]` as well yields a better bound.

For a real-valued random variable `X : Ω → ℝ` on a probability space `μ`, `E[X]` is
`∫ ω, X ω ∂μ` and `Var[X]` is `variance X μ`. The source's improvement is the observation that
Markov's inequality, applied as in Theorem 8.5.2 to the non-negative squared deviation
`Y := (X - E[X]) ^ 2` (whose expectation is `Var[X]`), gives the Chebyshev bound
`P[|X - E[X]| ≥ α] ≤ Var[X] / α ^ 2` (Theorem 8.5.2). The remark is formalized as the comparison of
that bound with the Markov bound applied to the source's original non-negative random variable; the
two bounds control different deviation events, so both are recorded side by side rather than
identified.
-/

universe u

open MeasureTheory ProbabilityTheory

public section

/-- Remark 8.5.1 (1). **Chebyshev: the variance controls the centered deviation.** Let
`X : Ω → ℝ` be a real-valued random variable on a probability space `(Ω, μ)` with finite second
moment (`MemLp X 2 μ`) and let `α > 0`. Chebyshev's inequality (Theorem 8.5.2) bounds the centered
absolute deviation by `μ.real {ω | α ≤ |X ω - μ[X]|} ≤ variance X μ / α ^ 2`. Knowing `Var[X]`
thus gives a distribution-sensitive bound on the deviation of `X` from its mean; this event is
different from the one-sided raw-value event controlled by Markov's inequality below, so no
pointwise numeric ordering between the two bounds is asserted. -/
theorem remark85_1_chebyshev_bound {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | α ≤ |X ω - μ[X]|} ≤ variance X μ / α ^ 2 := sorry

/-- Remark 8.5.1 (2). **Markov: with only the mean available.** Let `X : Ω → ℝ` be a
non-negative real-valued random variable (`AEMeasurable X μ`, `0 ≤ᵐ[μ] X`, `MemLp X 1 μ`) on a
probability space `(Ω, μ)` and let `α > 0`. Markov's inequality (Theorem 8.5.1) bounds the
one-sided raw-value event by `μ.real {ω | α ≤ X ω} ≤ (∫ ω, X ω ∂μ) / α`. When nothing beyond
`E[X]` is known this may be the only available bound; it is not claimed to be numerically
comparable with the Chebyshev bound of `remark85_1_chebyshev_bound`, which controls a different
(centered absolute) deviation event. -/
theorem remark85_1_markov_bound {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hXm : AEMeasurable X μ) (hX0 : 0 ≤ᵐ[μ] X)
    (hX1 : MemLp X 1 μ) {α : ℝ} (hα : 0 < α) :
    μ.real {ω | α ≤ X ω} ≤ (∫ ω, X ω ∂μ) / α := sorry

end

/-
Canonical reuse: the two bounds being compared are owned by mathlib.
`ProbabilityTheory.meas_ge_le_variance_div_sq` is the `ℝ≥0∞` Chebyshev bound for a finite measure,
`ProbabilityTheory.variance` is the real-valued variance `Var[X]`, and
`MeasureTheory.meas_ge_le_lintegral_div` is the general `ℝ≥0∞` Markov bound. These are more general
than the source, so they are only recorded here.
-/
#check @ProbabilityTheory.meas_ge_le_variance_div_sq
#check @ProbabilityTheory.variance
#check @MeasureTheory.meas_ge_le_lintegral_div
