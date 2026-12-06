/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_8

/-!
# Proposition 8.5.1: mean, variance and Chebyshev bound for the sample mean

In the standing setup of §8.5, let `{X_i}_{i ∈ I}` be a finite non-empty pairwise independent
family of real-valued random variables, all with the same distribution, common mean `μ₀` and common
variance `ν`, let `n := |I|`, and let `sampleMean X = (1/n) Σ_{i ∈ I} X_i` be the sample mean.
The source states three consequences:
(1) by linearity of expectation, `E[sampleMean X] = μ₀`;
(2) by the variance of a sum of pairwise independent variables (Theorem 8.4.8) together with the
scaling `Var[aX] = a² Var[X]` (Theorem 8.4.6 (ii)), `Var[sampleMean X] = ν / n`;
(3) by Chebyshev's inequality, for every `ε > 0`,
`P[|sampleMean X - μ₀| ≥ ε] ≤ ν / (n ε²)` (source eq. (8.25)).
The event `[|sampleMean X - μ₀| ≥ ε]` is written as `{ω | ε ≤ |sampleMean X ω - μ₀|}`.

The bound (3) — source eq. (8.25) — is the owner re-checked by `Ch8.Definition_8_5_2`.
-/

universe u v

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

public noncomputable section

/-- **Proposition 8.5.1 (1).** By linearity of expectation, the sample mean of a family
`IsSampleMeanFamily μ μ₀ ν ι X` has expectation `μ₀`: `E[sampleMean X] = μ₀`. -/
theorem integral_sampleMean_eq {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {μ₀ ν : ℝ}
    (hX : IsSampleMeanFamily μ μ₀ ν ι X) : μ[sampleMean X] = μ₀ := sorry

/-- **Proposition 8.5.1 (2).** Since the family is pairwise independent, the sample mean has
variance `ν / n` with `n := card ι`: `Var[sampleMean X; μ] = ν / (card ι : ℝ)`. -/
theorem variance_sampleMean_eq_variance_div_card {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι]
    {X : ι → Ω → ℝ} {μ₀ ν : ℝ} (hX : IsSampleMeanFamily μ μ₀ ν ι X) :
    variance (sampleMean X) μ = ν / (Fintype.card ι : ℝ) := sorry

/-- **Proposition 8.5.1 (3).** Chebyshev's inequality for the sample mean (source eq. (8.25)):
for every `ε > 0`, `μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ ν / (card ι * ε ^ 2)`. -/
theorem meas_sampleMean_sub_mean_ge_le {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {μ₀ ν : ℝ}
    (hX : IsSampleMeanFamily μ μ₀ ν ι X) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ ν / ((Fintype.card ι : ℝ) * ε ^ 2) := sorry

end

/- Canonical engines reused by Proposition 8.5.1 (check-only, no new declarations). -/
#check @ProbabilityTheory.IndepFun.variance_sum
#check @ProbabilityTheory.variance_const_mul
#check @ProbabilityTheory.meas_ge_le_variance_div_sq
#check @MeasureTheory.integral_finsetSum
#check @MeasureTheory.Measure.real
