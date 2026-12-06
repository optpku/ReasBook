/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Notation

/-!
# Theorem 8.4.1: linearity of expectation

The source (labelled `Theorem 8.14` inside §8.4, "Expectation and variance") states: if `X` and `Y`
are real-valued random variables on a probability distribution `P` and `a` is a real number, then
`E[X + Y] = E[X] + E[Y]` and `E[aX] = a · E[X]`.

The source proves this from the defining finite formula `E[X] = Σ_ω X(ω) P(ω)` by splitting the
sum, and it records the finiteness side condition (`E[X]`, `E[Y]` finite) needed for the additive
clause. Mathlib already owns the identities for the Bochner integral — the general owner of
expectation — as `MeasureTheory.integral_add` (`∫ (f + g) = ∫ f + ∫ g`, under `Integrable f μ`
and `Integrable g μ`) and `MeasureTheory.integral_const_mul` (`∫ c * f = c * ∫ f`, unconditional).
Here `E[·]` is the Bochner integral `μ[X] = ∫ x, X x ∂μ` against the probability measure `μ`, so the
source's finite sample-space sum is recovered as the discrete instance of this general surface
rather than copied literally. The two canonical owners are recorded in the reuse block at the end
of the file.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem 8.4.1 (1) (source "Theorem 8.14"). For real-valued random variables `X` and `Y` on a
probability space `(Ω, μ)` with finite expectations (`Integrable X μ`, `Integrable Y μ`), so that
`E[X]` and `E[Y]` are finite, `E[X + Y] = E[X] + E[Y]`, i.e.
`∫ ω, (X ω + Y ω) ∂μ = ∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ`. Here `μ[X] = ∫ x, X x ∂μ` is the expectation
`E[X]` (Bochner integral against the probability measure `μ`), and `X + Y` is the pointwise sum
`fun ω ↦ X ω + Y ω`. The finiteness hypotheses restore the source's own side condition for this
clause. -/
theorem integral_add_eq_add_integral (X Y : Ω → ℝ) (hX : Integrable X μ) (hY : Integrable Y μ) :
    ∫ ω, (X ω + Y ω) ∂μ = ∫ ω, X ω ∂μ + ∫ ω, Y ω ∂μ := by
      exact MeasureTheory.integral_add hX hY

/-- Theorem 8.4.1 (2) (source "Theorem 8.14"). For a real-valued random variable `X` on a
probability space `(Ω, μ)` and a real number `a`, `E[aX] = a E[X]`, i.e.
`∫ ω, a * X ω ∂μ = a * ∫ ω, X ω ∂μ`. -/
theorem integral_const_mul_eq_const_mul_integral (a : ℝ) (X : Ω → ℝ) :
    ∫ ω, a * X ω ∂μ = a * ∫ ω, X ω ∂μ := by
      exact MeasureTheory.integral_const_mul a X

end

/-
Canonical reuse block: mathlib owners of linearity of the Bochner integral. `integral_add` is the
exact owner of clause (1) and carries the `Integrable` hypotheses matching the source's finiteness
condition; `integral_const_mul` is the exact owner of clause (2) in its `RCLike`-scalar form and is
unconditional; `integral_add'` and `integral_smul` are the companion additive and scalar-action
generalizations recorded for downstream use.
-/
#check @MeasureTheory.integral_add
#check @MeasureTheory.integral_const_mul
#check @MeasureTheory.integral_smul
#check @MeasureTheory.integral_add'
