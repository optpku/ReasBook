/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exercise 8.4.9 (book Exercise 8.25): Jensen's inequality and its consequences

The source's finite expectation `E[·] = ∑_ω X(ω) P(ω)` is read, as elsewhere in §8.4, as the
Bochner integral `∫ ω, X ω ∂μ` against a probability measure `μ`; the source's `e^t` is
`Real.exp t` and `x^α` is `Real.rpow x α`, written `x ^ α`.

`ConvexOn.map_integral_le` additionally assumes `ContinuousOn f s` and `IsClosed s`, which
convexity on a real interval does not supply by itself (the continuity lemma
`ConvexOn.continuousOn` needs an open convex domain). These side conditions are therefore kept
explicit in the interval statement instead of being silently dropped. Each integrability
hypothesis is the source's side condition that the corresponding expectation exists as a real
number.
-/

open MeasureTheory
open scoped BigOperators

noncomputable section

public section

universe u v

variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Jensen integral bridge for the closed convex set case: for `f` convex and continuous on a
closed convex set `s` and a random variable `X` with values a.e. in `s`, `f (E[X]) ≤ E[f(X)]`.
This is the bridge to `ConvexOn.map_integral_le`. -/
theorem ProbabilityTheory.jensen_integral_le {s : Set ℝ} {f : ℝ → ℝ} {X : Ω → ℝ}
    (hf : ConvexOn ℝ s f) (hfc : ContinuousOn f s) (hs : IsClosed s)
    (hX : ∀ᵐ ω ∂μ, X ω ∈ s) (hintX : Integrable X μ)
    (hintfX : Integrable (fun ω ↦ f (X ω)) μ) :
    f (∫ ω, X ω ∂μ) ≤ ∫ ω, f (X ω) ∂μ := sorry

/-- Exercise 8.4.9 (a): Jensen's inequality on an interval. If `f` is convex and continuous on
the interval `Set.Icc a b`, and `X` takes values a.e. in `Set.Icc a b`, then
`f (E[X]) ≤ E[f(X)]`. -/
theorem ProbabilityTheory.jensen_integral_le_interval {a b : ℝ} {f : ℝ → ℝ} {X : Ω → ℝ}
    (ha : a ≤ b) (hf : ConvexOn ℝ (Set.Icc a b) f) (hfc : ContinuousOn f (Set.Icc a b))
    (hX : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (hintX : Integrable X μ)
    (hintfX : Integrable (fun ω ↦ f (X ω)) μ) :
    f (∫ ω, X ω ∂μ) ≤ ∫ ω, f (X ω) ∂μ := sorry

/-- Exercise 8.4.9 (b): for a.e. nonnegative `X` and `1 ≤ α`,
`(E[X]) ^ α ≤ E[X ^ α]`. -/
theorem ProbabilityTheory.expectation_rpow_ge {X : Ω → ℝ} {α : ℝ}
    (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hα : 1 ≤ α) (hintX : Integrable X μ)
    (hintXp : Integrable (fun ω ↦ X ω ^ α) μ) :
    (∫ ω, X ω ∂μ) ^ α ≤ ∫ ω, X ω ^ α ∂μ := sorry

/-- Exercise 8.4.9 (b): for a.e. nonnegative `X` and `0 < α ≤ 1`,
`E[X ^ α] ≤ (E[X]) ^ α`. -/
theorem ProbabilityTheory.expectation_rpow_le {X : Ω → ℝ} {α : ℝ}
    (hX : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hαpos : 0 < α) (hα : α ≤ 1) (hintX : Integrable X μ)
    (hintXp : Integrable (fun ω ↦ X ω ^ α) μ) :
    ∫ ω, X ω ^ α ∂μ ≤ (∫ ω, X ω ∂μ) ^ α := sorry

/-- Exercise 8.4.9 (c): for a.e. positive `X` with finite mean and finite log-moment,
`E[X] ≥ Real.exp (E[Real.log X])`. -/
theorem ProbabilityTheory.expectation_exp_expectation_log_le {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hXint : Integrable X μ)
    (hlog : Integrable (fun ω ↦ Real.log (X ω)) μ) :
    Real.exp (∫ ω, Real.log (X ω) ∂μ) ≤ ∫ ω, X ω ∂μ := sorry

/-- Exercise 8.4.9 (c), finite real form: `X` is a.e. positive and integrable, so `E[X] > 0`
and `Real.log (E[X]) ≥ E[Real.log X]`. -/
theorem ProbabilityTheory.expectation_log_le {X : Ω → ℝ}
    (hX : ∀ᵐ ω ∂μ, 0 < X ω) (hXint : Integrable X μ)
    (hlog : Integrable (fun ω ↦ Real.log (X ω)) μ) :
    ∫ ω, Real.log (X ω) ∂μ ≤ Real.log (∫ ω, X ω ∂μ) := sorry

/-- Exercise 8.4.9 (d): arithmetic–geometric mean inequality for positive numbers
`x_1, ..., x_n` with `0 < n`, `(∏ i, x i) ^ (n : ℝ)⁻¹ ≤ (∑ i, x i) / (n : ℝ)`. -/
theorem ProbabilityTheory.amgm {n : ℕ} [NeZero n] {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    (∏ i, x i) ^ ((n : ℝ)⁻¹) ≤ (∑ i, x i) / (n : ℝ) := sorry

/-- Weighted arithmetic–geometric mean inequality for a nonempty finite family, the general
`Real.geom_mean_le_arith_mean` form bridging to the uniform-weight clause (d). -/
theorem ProbabilityTheory.amgm_weighted {ι : Type u} [Fintype ι] [Nonempty ι]
    {w x : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hwpos : 0 < ∑ i, w i) (hx : ∀ i, 0 < x i) :
    (∏ i, x i ^ w i) ^ (∑ i, w i)⁻¹ ≤ (∑ i, w i * x i) / ∑ i, w i := sorry

end

/-! Canonical mathlib owners underlying the clauses above. -/

#check ConvexOn.map_integral_le
#check ConvexOn.map_set_average_le
#check convexOn_rpow
#check Real.concaveOn_rpow
#check strictConcaveOn_log_Ioi
#check Real.geom_mean_le_arith_mean

/-- The source's finite-distribution Jensen statement requires no continuity or closed-interval premise. -/
public theorem AntStatements.Ch8.finite_jensen {Ω : Type*} [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (s : Set ℝ) (f : ℝ → ℝ)
    (hf : ConvexOn ℝ s f) (X : Ω → ℝ) (hX : ∀ ω, X ω ∈ s) :
    f (∫ ω, X ω ∂μ) ≤ ∫ ω, f (X ω) ∂μ := by sorry
