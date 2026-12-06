/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Moments.Variance

/-!
# Theorem 8.4.8: variance of a sum of pairwise independent random variables

The source (labelled `Theorem 8.20` inside §8.4, "Expectation and variance") states: if
`{X_i}_{i ∈ I}` is a finite, pairwise independent family of real-valued random variables, then
`Var[∑_{i ∈ I} X_i] = ∑_{i ∈ I} Var[X_i]`.

The canonical owner of this identity is mathlib's `ProbabilityTheory.IndepFun.variance_sum`,
stated for a general `Finset s`. The measure-theoretic version below uses the finite index type
`ι` and square integrability. The book's discrete finite sample space makes square integrability
automatic, yielding the second version.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

public noncomputable section

namespace ProbabilityTheory

/-- Theorem 8.4.8 (source "Theorem 8.20"). For a finite index type `ι` and a pairwise independent
family `X : ι → Ω → ℝ` of square-integrable real-valued random variables, the variance of the sum
is the sum of the variances:
`Var[∑ i, X i; μ] = ∑ i, Var[X i; μ]`. -/
theorem IndepFun.variance_univ_sum {ι : Type v} [Fintype ι] {Ω : Type u} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (hX : ∀ i, MemLp (X i) 2 μ) (h : Set.Pairwise Set.univ fun i j ↦ X i ⟂ᵢ[μ] X j) :
    variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
  IndepFun.variance_sum (s := Finset.univ) (fun i _ ↦ hX i)
    (fun {i} _ {j} _ hij ↦ h (Set.mem_univ i) (Set.mem_univ j) hij)

/-- Theorem 8.4.8 in the book's finite sample-space setting. Every random variable is square
integrable, so pairwise independence suffices. -/
theorem IndepFun.variance_univ_sum_finite
    {ι : Type v} [Fintype ι] {Ω : Type u} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ι → Ω → ℝ}
    (h : Set.Pairwise Set.univ fun i j ↦ X i ⟂ᵢ[μ] X j) :
    variance (∑ i, X i) μ = ∑ i, variance (X i) μ :=
  IndepFun.variance_univ_sum (fun _ ↦ MemLp.of_discrete) h

end ProbabilityTheory

/-
Canonical reuse block: the mathlib owner of the pairwise-independent sum identity, its
unconditional covariance form, and the two-variable analogue.
-/
#check @ProbabilityTheory.IndepFun.variance_sum
#check @ProbabilityTheory.variance_sum
#check @ProbabilityTheory.IndepFun.variance_add
