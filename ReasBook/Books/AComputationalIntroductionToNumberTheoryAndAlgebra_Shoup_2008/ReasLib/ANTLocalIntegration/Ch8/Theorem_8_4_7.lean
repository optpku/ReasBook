/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_6

/-!
# Theorem 8.4.7: expectation of a square dominates the square of the expectation

The source (labelled `Theorem 8.19` inside §8.4, "Expectation and variance") states that if `X` is
a real-valued random variable, then `E[X²] ≥ (E[X])²`.

As in Theorem 8.4.6, the source's finite-model expectation `E[X] = Σ_ω X(ω) P(ω)` is recovered as
the discrete instance of the measure-theoretic surface used throughout §8.4: `E[·]` is the
Bochner integral `μ[X]` against a probability measure `μ`. The finiteness condition `MemLp X 2 μ`
is the source's side condition that the second moment (and hence the first moment) exists; it is
exactly the hypothesis under which Theorem 8.4.6 (1) holds. The proof route recorded in the source
is Theorem 8.18 (i) together with `Var[X] ≥ 0`, i.e. mathlib's `variance_eq_sub` and
`variance_nonneg`, recorded in the reuse block below.
-/

open MeasureTheory ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem 8.4.7 (source "Theorem 8.19"). For a real-valued random variable `X` with finite second
moment, `E[X²] ≥ (E[X])²`, i.e. `0 ≤ μ[X ^ 2] - μ[X] ^ 2`. -/
theorem ProbabilityTheory.expectation_sq_sub_sq_nonneg {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    0 ≤ μ[X ^ 2] - μ[X] ^ 2 := by
  rw [← variance_eq_sub hX]
  exact variance_nonneg X μ

end

/- Canonical reuse block: the variance-layer owner supplying the source's proof route. -/
#check @ProbabilityTheory.variance_nonneg
