/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Definition 8.4.1: expectation of a real-valued random variable

For a probability distribution `P` on a finite sample space `Ω` and a real-valued random variable
`X : Ω → ℝ`, the expectation is the finite weighted sum
`E[X] := ∑_{ω ∈ Ω} X(ω) P(ω)`, formalized as `PMF.expectation p X` with the real weight
`(p ω).toReal`. The definition always makes sense on a finite sample space, so no integrability
assumption is part of the owner. The canonical measure-theoretic meaning is the Bochner integral
`∫ ω, X ω ∂p.toMeasure`, and `PMF.expectation_eq_integral` bridges the two layers.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

public noncomputable section

namespace ProbabilityTheory

namespace PMF

/-- Definition 8.4.1: the expectation of a real-valued random variable `X` under a probability
distribution `p` on a finite sample space `Ω`, i.e. `E[X] = ∑ ω, X ω * P(ω)` as in (8.18). -/
noncomputable def expectation {Ω : Type u} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω, X ω * (p ω).toReal

/-- Definition 8.4.1: the defining weighted-sum formula for `PMF.expectation`. -/
theorem expectation_def {Ω : Type u} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    expectation p X = ∑ ω, X ω * (p ω).toReal := sorry

/-- Definition 8.4.1: pointwise form of the expectation, with the probability weight displayed
first: `E[X] = ∑ ω, P(ω) * X ω`. -/
theorem expectation_apply {Ω : Type u} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    expectation p X = ∑ ω : Ω, (p ω).toReal * X ω := sorry

/-- Definition 8.4.1: the finite weighted sum agrees with the canonical measure-theoretic
expectation `∫ ω, X ω ∂p.toMeasure`, via `PMF.integral_eq_sum`. -/
theorem expectation_eq_integral {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (X : Ω → ℝ) :
    expectation p X = ∫ ω, X ω ∂p.toMeasure := sorry

end PMF

end ProbabilityTheory
