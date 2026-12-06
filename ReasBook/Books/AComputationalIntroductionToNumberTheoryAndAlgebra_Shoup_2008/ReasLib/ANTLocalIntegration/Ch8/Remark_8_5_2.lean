/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2

/-!
# Remark 8.5.2: moments of the sample mean

The source passage preceding eq. (8.25) of §8.5 observes that for a finite, non-empty, pairwise
independent family `{X_i}_{i ∈ I}` of real-valued random variables with a common distribution,
written `μ` for the common mean, `ν` for the common variance and `n := |I|`, the sample mean
`sampleMean X = (1/n) Σ_{i ∈ I} X_i` satisfies

  `E[sampleMean X] = μ`   and   `Var[sampleMean X] = ν / n`.

The family setup is owned by `IsSampleMeanFamily` and the sample mean by `sampleMean`; this remark
only adds the two moment identities below, one per source clause. The Chebyshev bound (8.25) and
the high-probability statement (8.26) are owned by `Definition 8.5.2` and `Remark 8.5.3`.
-/

universe u v

open MeasureTheory ProbabilityTheory

public section

/-- Remark 8.5.2 (1): the sample mean of a finite non-empty pairwise independent identically
distributed family with common mean `μ₀` has expectation `μ₀`, i.e. `E[sampleMean X] = μ₀`. -/
theorem sampleMean_mean {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {μ₀ ν : ℝ}
    (hX : IsSampleMeanFamily μ μ₀ ν ι X) : μ[sampleMean X] = μ₀ := sorry

/-- Remark 8.5.2 (2): the sample mean of a finite non-empty pairwise independent identically
distributed family with common variance `ν` has variance `ν / n`, where `n := |I|` is the
cardinality of the index type, i.e. `Var[sampleMean X] = ν / card ι`. -/
theorem sampleMean_variance {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ} {μ₀ ν : ℝ}
    (hX : IsSampleMeanFamily μ μ₀ ν ι X) :
    variance (sampleMean X) μ = ν / (Fintype.card ι : ℝ) := sorry

end
