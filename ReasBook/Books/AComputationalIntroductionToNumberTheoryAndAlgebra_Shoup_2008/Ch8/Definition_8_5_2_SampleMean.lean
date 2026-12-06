/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib

/-!
# Sample mean of a finite family of real-valued functions

The source passage after eq. (8.26) of §8.5 defines the **sample mean** of a finite family
`{X_i}_{i ∈ I}` of real-valued random variables, with `n := |I|`, as

  `X := (1/n) Σ_{i ∈ I} X_i`.

This is the normalized average that all of the source's Chebyshev/concentration estimates
(inequalities (8.25)–(8.28)) are phrased in. It is a genuine primitive reusable across the
Chebyshev and law-of-large-numbers items of the chapter, so it is exposed here as a standalone
declaration together with its defining equation.

The same passage fixes the standing family hypothesis for (8.25)-(8.28): a finite non-empty
pairwise independent family of real-valued random variables with a common distribution, common
mean `μ₀` and common variance `ν`. That hypothesis is packaged below as `IsSampleMeanFamily` so
that the Chebyshev, law-of-large-numbers, and Bernoulli items share one owner.
-/

universe u v

open MeasureTheory ProbabilityTheory

@[expose] public section

/-- The sample mean `X = (1/n) Σ_i X_i` of a finite family `X : ι → Ω → ℝ` of real-valued
functions, with `n := Fintype.card ι`; the value at `ω` is `(card ι)⁻¹ * Σ_i X i ω`. -/
noncomputable def sampleMean {Ω : Type u} {ι : Type v} [Fintype ι] (X : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω

/-- The defining equation of `sampleMean`: the value at `ω` is `(card ι)⁻¹ * Σ_i X i ω`. -/
theorem sampleMean_def {Ω : Type u} {ι : Type v} [Fintype ι] (X : ι → Ω → ℝ) (ω : Ω) :
    sampleMean X ω = (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω := sorry

/-- The source family of the sample-mean estimates (8.25)-(8.28): for a finite non-empty index
type `ι`, the family `X : ι → Ω → ℝ` consists of real-valued random variables on `(Ω, μ)` that
are pairwise independent, identically distributed, square-integrable, with common mean `μ₀` and
common variance `ν = Var[X_i]`. -/
structure IsSampleMeanFamily {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) (μ₀ ν : ℝ)
    (ι : Type v) (X : ι → Ω → ℝ) : Prop where
  /-- Every member of the family has a finite second moment. -/
  memLp : ∀ i, MemLp (X i) 2 μ
  /-- Distinct members of the family are independent. -/
  pairwise_indep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j
  /-- All members have the common mean `μ₀`. -/
  mean_eq : ∀ i, μ[X i] = μ₀
  /-- All members have the common variance `ν`. -/
  variance_eq : ∀ i, variance (X i) μ = ν
  /-- The family members are identically distributed on the common probability measure. -/
  identDistrib : ∀ i j, IdentDistrib (X i) (X j) μ μ

/-- The common variance `ν` of an `IsSampleMeanFamily` is nonnegative. -/
theorem IsSampleMeanFamily.variance_nonneg {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {μ₀ ν : ℝ} {ι : Type v} [Nonempty ι] {X : ι → Ω → ℝ}
    (hX : IsSampleMeanFamily μ μ₀ ν ι X) : 0 ≤ ν := sorry

/-- Constructor for `IsSampleMeanFamily` from the source setup data. -/
theorem IsSampleMeanFamily.ofChebyshevSetup {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω)
    (μ₀ ν : ℝ) (ι : Type v) (X : ι → Ω → ℝ) (hmemLp : ∀ i, MemLp (X i) 2 μ)
    (hindep : Pairwise fun i j ↦ X i ⟂ᵢ[μ] X j) (hmean : ∀ i, μ[X i] = μ₀)
    (hvar : ∀ i, variance (X i) μ = ν)
    (hident : ∀ i j, IdentDistrib (X i) (X j) μ μ) :
    IsSampleMeanFamily μ μ₀ ν ι X where
  memLp := hmemLp
  pairwise_indep := hindep
  mean_eq := hmean
  variance_eq := hvar
  identDistrib := hident

/-- Specification companion for `IsSampleMeanFamily`, exposing the source setup together. -/
theorem IsSampleMeanFamily.spec {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} {μ₀ ν : ℝ} {ι : Type v} {X : ι → Ω → ℝ}
    (hX : IsSampleMeanFamily μ μ₀ ν ι X) :
    (∀ i, MemLp (X i) 2 μ) ∧ Pairwise (fun i j ↦ X i ⟂ᵢ[μ] X j) ∧
      (∀ i, μ[X i] = μ₀) ∧ (∀ i, variance (X i) μ = ν) ∧
      (∀ i j, IdentDistrib (X i) (X j) μ μ) := sorry

end
