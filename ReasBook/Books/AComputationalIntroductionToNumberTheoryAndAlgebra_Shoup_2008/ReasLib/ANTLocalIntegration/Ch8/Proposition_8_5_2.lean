/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Measure.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_9

/-!
# Proposition 8.5.2: Chebyshev bound for `0/1`-valued sample means

The source specializes the sample-mean Chebyshev estimate (8.25) to the case where each `X_i` is a
`0/1`-valued random variable, taking the value `1` with probability `p` and `0` with probability
`q := 1 - p`. Then `E[X_i] = p` and `Var[X_i] = p q`, and (8.25) yields, for every `ε > 0`,

  `P[|X̄ - p| ≥ ε] ≤ p q / (n ε²)`   (8.27),

with `X̄ = (1/n) Σ_{i ∈ I} X_i` the sample mean (`sampleMean`) and `n := |I|`.

The `0/1` law is stated directly as `X i =ᵐ[μ] {ω | X i ω = 1}.indicator 1`, together with the
source probability `μ.real {X i = 1} = p`. The general bound (8.25) is the existing owner
`meas_sampleMean_sub_mean_ge_le`, and the `0/1` variance computation is Theorem
8.4.9 (`variance_zero_one_valued`). The compact presentations through the Bernoulli law
`Ber(1, 0, p) = bernoulliMeasure 1 0 p` are recorded as separate bridges.
-/

universe u v

open MeasureTheory ProbabilityTheory

public section

/-- Bridge for Proposition 8.5.2: a finite family of real-valued random variables on a probability
space that is pairwise independent, is `0/1`-valued and has `P[X i = 1] = p` is an
`IsSampleMeanFamily` with common mean `p` and common variance `p * (1 - p)`, where `1 - p` is the
source's `q`. -/
theorem isSampleMeanFamily_of_zeroOne {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Finite ι] (X : ι → Ω → ℝ) (p : unitInterval)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (h01 : ∀ i, X i =ᵐ[μ] {ω | X i ω = 1}.indicator 1)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hp1 : ∀ i, μ.real {ω | X i ω = 1} = (p : ℝ)) :
    IsSampleMeanFamily μ (p : ℝ) ((p : ℝ) * (1 - (p : ℝ))) ι X := sorry

/-- Variance of the sample mean under the source's `0/1` setup: the source's `Var[X̄] = p q / n`
step, with `q := 1 - p` and `n := |I|`. -/
theorem variance_sampleMean_of_zeroOne {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ)
    (p : unitInterval) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (h01 : ∀ i, X i =ᵐ[μ] {ω | X i ω = 1}.indicator 1)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hp1 : ∀ i, μ.real {ω | X i ω = 1} = (p : ℝ)) :
    variance (sampleMean X) μ =
      (p : ℝ) * (1 - (p : ℝ)) / (Fintype.card ι : ℝ) := sorry

/-- Proposition 8.5.2 (source eq. (8.27)). Let `{X_i}_{i ∈ I}` be a finite non-empty pairwise
independent family of real-valued random variables on a probability space `(Ω, μ)`, each taking
the value `1` with probability `p : unitInterval` and `0` with probability `q := 1 - p`. Then for
every `ε > 0`,

  `P[|X̄ - p| ≥ ε] ≤ p q / (n ε²)`,

i.e. `μ.real {ω | ε ≤ |sampleMean X ω - p|} ≤ p * (1 - p) / ((card ι : ℝ) * ε ^ 2)`,
where `sampleMean X = (1/n) Σ_i X_i` and `n := |I|`. -/
theorem isSampleMeanFamily_meas_abs_sub_ge_le_prob_mul_compl_div_sq {Ω : Type u}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι]
    [Nonempty ι] (X : ι → Ω → ℝ) (p : unitInterval)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (h01 : ∀ i, X i =ᵐ[μ] {ω | X i ω = 1}.indicator 1)
    (hmeas : ∀ i, AEStronglyMeasurable (X i) μ)
    (hp1 : ∀ i, μ.real {ω | X i ω = 1} = (p : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |sampleMean X ω - (p : ℝ)|} ≤
      (p : ℝ) * (1 - (p : ℝ)) / ((Fintype.card ι : ℝ) * ε ^ 2) := sorry

/-- Compact Bernoulli-law presentation of the bridge in `isSampleMeanFamily_of_zeroOne`: a finite
pairwise independent family each with law `Ber(1, 0, p)` is an `IsSampleMeanFamily` with common
mean `p` and common variance `p * (1 - p)`. -/
theorem isSampleMeanFamily_of_bernoulli {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Finite ι] (X : ι → Ω → ℝ) (p : unitInterval)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) μ) :
    IsSampleMeanFamily μ (p : ℝ) ((p : ℝ) * (1 - (p : ℝ))) ι X := sorry

/-- Variance of the sample mean when each `X i` has law `Ber(1, 0, p)`: the source's
`Var[X̄] = p q / n` step, with `q := 1 - p` and `n := |I|`. -/
theorem variance_sampleMean_of_bernoulli {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] (X : ι → Ω → ℝ)
    (p : unitInterval) (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) μ) :
    variance (sampleMean X) μ =
      (p : ℝ) * (1 - (p : ℝ)) / (Fintype.card ι : ℝ) := sorry

/-- Compact canonical-probability version of Proposition 8.5.2: with the common `0/1` law given as
the Bernoulli law `Ber(1, 0, p)`, for every `ε > 0` one has
`P[|X̄ - p| ≥ ε] ≤ p q / (n ε²)` with `q := 1 - p`. -/
theorem isSampleMeanFamily_meas_abs_sub_ge_le_bernoulli {Ω : Type u}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι]
    [Nonempty ι] (X : ι → Ω → ℝ) (p : unitInterval)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j)
    (hlaw : ∀ i, HasLaw (X i) (bernoulliMeasure 1 0 p) μ)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ |sampleMean X ω - (p : ℝ)|} ≤
      (p : ℝ) * (1 - (p : ℝ)) / ((Fintype.card ι : ℝ) * ε ^ 2) := sorry

end

/-
Canonical reuse: the `0/1` law gives `E[X_i] = P[X_i = 1] = p` and Theorem 8.4.9
(`variance_zero_one_valued`) gives `Var[X_i] = p (1 - p)`, while eq. (8.25) is
`meas_sampleMean_sub_mean_ge_le`. The Bernoulli law and its integral identify the
compact distribution-law presentation with the same setup. These owners are imported rather than
re-declared.
-/
#check @ProbabilityTheory.bernoulliMeasure
#check @ProbabilityTheory.integral_bernoulliMeasure
#check @ProbabilityTheory.HasLaw.measureReal_eq
#check @meas_sampleMean_sub_mean_ge_le
#check @variance_zero_one_valued
