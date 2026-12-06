/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ConditionalProbability

/-!
# Conditional probability of an event under a discrete law

For a probability mass function `P` on a countable sample space `Ω` and an event `B` of nonzero
mass, the conditional probability of an event `A` given `B` is the `B`-conditional mass of `A`.
It is the value on `A` of mathlib's conditional measure `P.toMeasure[|B]`, and it is computed
both as the sum over the outcomes `ω` of `A` of the conditional point masses `P({ω}) / P[B]` and
as the ratio `P[A ∩ B] / P[B]`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

@[expose] public section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]

namespace ProbabilityTheory

namespace PMF

/-- The conditional probability `P[A | B]` of an event `A` given an event `B` of nonzero mass
under the discrete law `P`: the mass that mathlib's conditional measure `P.toMeasure[|B]`
assigns to `A`. The side condition `P[B] ≠ 0` is the explicit hypothesis `hB`. -/
noncomputable def condProb (P : PMF Ω) (A B : Set Ω) (hB : P.toMeasure B ≠ 0) : ENNReal :=
  P.toMeasure[A | B]

/-- The conditional probability `P[A | B]` is by definition the value of the conditional measure
`P.toMeasure[|B]` on the event `A`. -/
theorem condProb_def (P : PMF Ω) (A B : Set Ω) (hB : P.toMeasure B ≠ 0) :
    condProb P A B hB = P.toMeasure[A | B] := rfl

/-- The conditional probability as a sum over the outcomes of `A` of the conditional point
masses: `P[A | B] = ∑_{ω ∈ A} P({ω} | B)`, where `P({ω} | B) = (P.toMeasure B)⁻¹ * P {ω}` is
the point mass of mathlib's conditional measure `P.toMeasure[|B]` at `ω`. -/
theorem condProb_eq_tsum_indicator (P : PMF Ω) (A B : Set Ω) (hB : P.toMeasure B ≠ 0) :
    condProb P A B hB = ∑' ω, A.indicator (fun ω ↦ P.toMeasure[|B] {ω}) ω := sorry

/-- The ratio presentation of the conditional probability:
`P[A | B] = P[A ∩ B] / P[B]`, written as `(P.toMeasure B)⁻¹ * P.toMeasure (A ∩ B)`. -/
theorem condProb_eq_inv_mul_inter (P : PMF Ω) (A B : Set Ω) (hB : P.toMeasure B ≠ 0)
    (hBm : MeasurableSet B) :
    condProb P A B hB = (P.toMeasure B)⁻¹ * P.toMeasure (A ∩ B) := sorry

end PMF

end ProbabilityTheory

end
