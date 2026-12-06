/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_5_ConditionalDistribution
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Conditional expectation given an event

Let `p : PMF Ω` be a probability distribution on a finite sample space `Ω`, let `B : Set Ω` be an
event with `p[B] ≠ 0`, and let `X : Ω → ℝ` be a real-valued random variable. The *conditional
expectation of `X` given `B`* is the expectation `E[X]` computed relative to the conditional
distribution `P(· | B) = PMF.condPMF p B hB`:

`E[X | B] = ∑_ω X ω · P(ω | B) = P[B]⁻¹ · ∑_{ω ∈ B} X ω · P(ω)`.

The owner is the plain real number `PositionedExpectation.condExpectation p X B hB`; the two
displayed presentations are the spec lemmas `condExpectation_apply` (weighted sum against the
conditional mass `P(ω | B)`) and `condExpectation_on_event` (sum over the event `B`), and
`condExpectation_eq_integral_cond` bridges to the chapter's measure-level convention
`∫ ω, X ω ∂p.toMeasure[|B]`.

Finite sample spaces need no integrability assumption, so the owner only carries `[Fintype Ω]`;
the measurable-space assumptions enter solely through the event mass `p[B] ≠ 0`, matching the
ambient context of the chapter's measure-level statements.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

public section

universe u

namespace PositionedExpectation

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The conditional expectation `E[X | B]` of the real-valued random variable `X` given an event `B`
of nonzero probability `p[B] ≠ 0`, defined as the expectation of `X` relative to the conditional
distribution `P(· | B) = PMF.condPMF p B hB`, i.e. the conditional weighted sum
`∑_ω X ω · P(ω | B)`. -/
noncomputable def condExpectation (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) : ℝ :=
  PMF.expectation (PMF.condPMF p B hB) X

/-- Definitional companion: the conditional expectation is the plain expectation of `X` under the
conditional distribution `P(· | B) = PMF.condPMF p B hB`. -/
theorem condExpectation_def (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    condExpectation p X B hB = PMF.expectation (PMF.condPMF p B hB) X := sorry

/-- Normal form, `E[X | B] = ∑_ω X ω · P(ω | B)`, with the real weight `P(ω | B)` being the mass
assigned by the conditional distribution `PMF.condPMF p B hB` at the outcome `ω`. -/
theorem condExpectation_apply (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    condExpectation p X B hB = ∑ ω, X ω * (PMF.condPMF p B hB ω).toReal := sorry

/-- Consistency of the conditional expectation with the plain expectation under Definition 8.4.1:
the conditional expectation is the expectation of `X` relative to the conditional distribution
`P(· | B) = PMF.condPMF p B hB`. -/
theorem condExpectation_eq_expectation_condPMF (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    condExpectation p X B hB = PMF.expectation (PMF.condPMF p B hB) X := sorry

/-- The event form `E[X | B] = p[B]⁻¹ · ∑_{ω ∈ B} X ω · P(ω)`, with the
summation restricted to the outcomes of the event `B` by the indicator of `B`. -/
theorem condExpectation_on_event (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    condExpectation p X B hB
      = (p.toMeasure B).toReal⁻¹ * (∑ ω : Ω, (B.indicator fun ω => X ω * (p ω).toReal) ω) := sorry

/-- The event form of the conditional expectation with the sum over `Finset.univ.filter (· ∈ B)`
rather than an indicator function, for a decidable event `B`. -/
theorem condExpectation_sum_filter (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) [DecidablePred (· ∈ B)] :
    condExpectation p X B hB
      = (p.toMeasure B).toReal⁻¹ * ∑ ω : Ω, if ω ∈ B then X ω * (p ω).toReal else 0 := sorry

/-- As used throughout the chapter: the conditional expectation agrees with the
measure-level convention `E[X | B] = ∫ ω, X ω ∂p.toMeasure[|B]`, the expectation relative to
mathlib's conditional measure `ProbabilityTheory.cond p.toMeasure B`. -/
theorem condExpectation_eq_integral_cond (p : PMF Ω) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    condExpectation p X B hB = ∫ ω, X ω ∂p.toMeasure[|B] := sorry

/-- Transport/well-definedness companion — pointwise equal random variables have
the same conditional expectation given `B`. -/
theorem condExpectation_congr (p : PMF Ω) {X Y : Ω → ℝ} (h : ∀ ω, X ω = Y ω) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    condExpectation p X B hB = condExpectation p Y B hB := sorry

/-- The conditional expectation of a constant random variable is that constant. -/
theorem condExpectation_const (p : PMF Ω) (c : ℝ) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    condExpectation p (fun _ => c) B hB = c := sorry

/-- Additivity of the conditional expectation in the random variable. -/
theorem condExpectation_add (p : PMF Ω) (X Y : Ω → ℝ) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    condExpectation p (fun ω => X ω + Y ω) B hB
      = condExpectation p X B hB + condExpectation p Y B hB := sorry

/-- Homogeneity of the conditional expectation in the random variable. -/
theorem condExpectation_smul (p : PMF Ω) (c : ℝ) (X : Ω → ℝ) (B : Set Ω)
    (hB : p.toMeasure B ≠ 0) :
    condExpectation p (fun ω => c * X ω) B hB = c * condExpectation p X B hB := sorry

end PositionedExpectation
