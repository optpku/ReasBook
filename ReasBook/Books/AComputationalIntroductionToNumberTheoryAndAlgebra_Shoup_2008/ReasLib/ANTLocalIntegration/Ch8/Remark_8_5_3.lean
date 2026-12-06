/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean

/-!
# Remark 8.5.3: the high-probability form of the sample-mean bound

The source remark observes that inequality (8.25), the Chebyshev bound
`μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ ν / ((card ι : ℝ) * ε ^ 2)`, immediately yields (8.26):
for all `ε > 0` and `δ > 0` there exists `n₀` (depending on `ε`, `δ` and the variance `ν`) such that
`n ≥ n₀` implies `P[|X̄ - μ₀| ≥ ε] ≤ δ`. No new object or law is introduced; the statement below
restates the corresponding clause of `Ch8.Definition_8_5_2`.
-/

universe u v

open MeasureTheory ProbabilityTheory

public section

/-- Remark 8.5.3. **High-probability form of the sample-mean bound** (source eq. (8.26)).
Let `(Ω, μ)` be a probability space, let `ν ≥ 0` be the common variance and `μ₀` the common mean of
a pairwise independent family `X : ι → Ω → ℝ` of square-integrable random variables, and let
`X̄ := sampleMean X` be the sample mean. For every `ε > 0` and `δ > 0` there exists `n₀ : ℕ`,
depending on `ε`, `δ` and `ν`, such that every finite index type `ι` with `n₀ ≤ card ι` satisfies

  `P[|X̄ - μ₀| ≥ ε] ≤ δ`,

i.e. `μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ δ`. Indeed (8.25) gives
`μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ ν / ((card ι : ℝ) * ε ^ 2) ≤ δ` once `n₀` is chosen with
`ν / ((n₀ : ℝ) * ε ^ 2) ≤ δ`. -/
theorem law_of_large_numbers_high_probability {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {μ₀ ν : ℝ} (hνnn : 0 ≤ ν) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ n₀ : ℕ, ∀ {ι : Type v} [Fintype ι] {X : ι → Ω → ℝ},
      n₀ ≤ Fintype.card ι →
      (∀ i, MemLp (X i) 2 μ) →
      Pairwise (fun i j ↦ X i ⟂ᵢ[μ] X j) →
      (∀ i, μ[X i] = μ₀) →
      (∀ i, variance (X i) μ = ν) →
      μ.real {ω | ε ≤ |sampleMean X ω - μ₀|} ≤ δ := sorry

end
