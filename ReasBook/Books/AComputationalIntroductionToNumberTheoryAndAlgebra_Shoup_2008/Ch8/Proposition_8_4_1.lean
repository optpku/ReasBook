/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation

/-!
# Proposition 8.4.1: expectation of a finite sum

The source states (eq. (8.21)) that for a finite family `{Xᵢ}_{i ∈ I}` of real-valued random
variables one has `E[∑_{i ∈ I} Xᵢ] = ∑_{i ∈ I} E[Xᵢ]`, obtained from linearity of expectation by
induction over the finite index set.

Here a random variable is a plain function `Ω → ℝ` on a probability space `(Ω, μ)` and the
expectation `E[X]` is the Bochner integral `∫ ω, X ω ∂μ` against the probability measure `μ`, the
same surface as the chapter's `Theorem 8.4.1`. The finite index set `I` is a `Finset ι`; the
source's requirement that the expectations be finite is the integrability side condition
`∀ i ∈ s, Integrable (X i) μ`. Mathlib already owns the identity as
`MeasureTheory.integral_finsetSum`; the reuse block at the end of the file records it.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

/-
Proposition 8.4.1 (eq. (8.21)). For a finite family `{Xᵢ}_{i ∈ s}` of real-valued random
variables on a probability space `(Ω, μ)` with finite expectations (`Integrable (X i) μ` for each
`i ∈ s`), the expectation of the finite sum is the sum of the expectations,
`E[∑_{i ∈ s} Xᵢ] = ∑_{i ∈ s} E[Xᵢ]`, i.e.
`∫ ω, ∑ i ∈ s, X i ω ∂μ = ∑ i ∈ s, ∫ ω, X i ω ∂μ`. Mathlib owns this identity as the
finite-sum linearity of the Bochner integral `MeasureTheory.integral_finsetSum`.
-/
#check (MeasureTheory.integral_finsetSum :
  ∀ {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Finset ι) (X : ι → Ω → ℝ),
    (∀ i ∈ s, Integrable (X i) μ) → (∫ ω, ∑ i ∈ s, X i ω ∂μ = ∑ i ∈ s, ∫ ω, X i ω ∂μ))
