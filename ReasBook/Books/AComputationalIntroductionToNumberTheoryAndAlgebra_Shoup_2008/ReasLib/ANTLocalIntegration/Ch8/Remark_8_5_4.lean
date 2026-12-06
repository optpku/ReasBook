/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean

/-!
# Remark 8.5.4: the law of large numbers

The source passage after eq. (8.26) of §8.5 says, in words:

  As `n` gets large, the sample mean closely approximates the expected value `μ` with high
  probability.

This is the verbal reading of (8.26), restated for a finite, nonempty,
pairwise independent family `X : ι → Ω → ℝ` of square-integrable random variables with common
mean `μ₀` and common variance `ν ≥ 0`: for every `ε > 0` and `δ > 0` there is a sample-size
threshold `n₀` such that every nonempty index type `ι` with `n₀ ≤ card ι` satisfies
`P[|sampleMean X - μ₀| ≥ ε] ≤ δ`.

The labeled statement below keeps the source's quantifier order `∀ ε > 0, ∀ δ > 0, ∃ n₀, ∀ ι`
per-(`ε`, `δ`) form, together with the source's nonemptiness of the family (so that
`n = card ι ≥ 1`). It is a thin bridge to the canonical threshold owner
`Ch8.Remark_8_5_3.law_of_large_numbers_high_probability`.
-/

universe u v

open MeasureTheory ProbabilityTheory

public section

/-- Remark 8.5.4. **Law of large numbers: the sample mean approximates the mean with high
probability** (the verbal reading of source eq. (8.26)). Let `(Ω, μ)` be a probability space,
`ν ≥ 0` the common variance and `μ₀` the common mean. For every `ε > 0` and `δ > 0` there exists
`n₀ : ℕ`, depending on `ε`, `δ` and `ν`, such that for every finite, nonempty index type `ι` with
`n₀ ≤ card ι` and every family `X : ι → Ω → ℝ` with the source setup
`IsSampleMeanFamily μ μ₀ ν ι X` (square-integrable, pairwise independent, identically distributed,
common mean `μ₀` and common variance `ν`),

  `P[|sampleMean X - μ₀| ≥ ε] ≤ δ`,

i.e. `μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ δ`. -/
theorem sampleMeanApproximatesMeanWithHighProbability {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {μ₀ ν : ℝ} (hνnn : 0 ≤ ν) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {ι : Type v} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ},
      n₀ ≤ Fintype.card ι → IsSampleMeanFamily μ μ₀ ν ι X →
      μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ δ := sorry

end
