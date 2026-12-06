/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_3_ConditionalExpectation

/-!
# Definition 8.4.3: conditional expectation given an event

Let `B` be an event with `P[B] ≠ 0` and let `X` be a real-valued random variable on a finite sample
space. The conditional expectation `E[X | B]` is the expectation of `X` relative to the conditional
distribution `P(· | B)`, so that
`E[X | B] = ∑_ω X ω · P(ω | B) = P[B]⁻¹ · ∑_{ω ∈ B} X ω · P(ω)`.

The reusable owner and its spec, transport, and linearity companions live in
`Ch8.Definition_8_4_3_ConditionalExpectation`; this file labels the owner and the two displayed
formulas of the definition.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

public section

universe u

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Definition 8.4.3: for an event `B` with `p[B] ≠ 0` and a real-valued random variable `X` on a
finite sample space, the conditional expectation `E[X | B]` is the expected value of `X` relative to
the conditional distribution `P(· | B) = PMF.condPMF p B hB`. -/
noncomputable def conditionalExpectation (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) : ℝ :=
  PositionedExpectation.condExpectation p X B hB

/-- Definition 8.4.3: `E[X | B] = ∑_ω X ω · P(ω | B)`, the weighted sum of `X` against the
conditional mass `P(ω | B)` of the conditional distribution `P(· | B)`. -/
theorem conditionalExpectation_apply (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    conditionalExpectation p X B hB = ∑ ω, X ω * (PMF.condPMF p B hB ω).toReal := sorry

/-- Definition 8.4.3: the restricted-sum presentation
`E[X | B] = P[B]⁻¹ · ∑_{ω ∈ B} X ω · P(ω)`, the weighted sum over the outcomes of the event `B`,
written with the indicator of `B` (equivalently over `Finset.univ.filter (· ∈ B)` for decidable
`B`). -/
theorem conditionalExpectation_on_event (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    conditionalExpectation p X B hB
      = (p.toMeasure B).toReal⁻¹ * (∑ ω : Ω, (B.indicator fun ω ↦ X ω * (p ω).toReal) ω) := sorry
