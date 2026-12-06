/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Indicator
public import Mathlib.Probability.Notation
public import Mathlib.Probability.Independence.Integration
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1

/-!
# Expectations of independent products and of 0/1-valued random variables

The Job's Theorem 8.4.3 (printed Theorem 8.15) is the product identity
`source_expectation_product_of_independent` below. This module also owns the measure-theoretic
companions of Job Theorem 8.4.4 (printed Theorem 8.16).
The latter states that if `X` is a
0/1-valued random variable, then `E[X] = P[X = 1]`. The source proves this directly from the
defining finite formula `E[X] = 0 · P[X = 0] + 1 · P[X = 1] = P[X = 1]`.

In the measure-theoretic formulation used throughout §8.4, a 0/1-valued random variable `X` is an
`Ω → ℝ` function that is measurable and takes only the values `0` and `1`; equivalently it is
almost everywhere with the indicator `{ω | X ω = 1}.indicator 1`. Its expectation `E[X]` is the
Bochner integral `μ[X] = ∫ x, X x ∂μ` against the probability measure `μ` (the source's
distribution `P`), and the event probability `P[X = 1]` is the real measure
`μ.real {ω | X ω = 1}`
of the set where `X` takes the value `1`.

Mathlib already owns the indicator form of the identity as
`MeasureTheory.integral_indicator_one`, which computes
`∫ x, s.indicator 1 x ∂μ = μ.real s` for a measurable set `s`. The source's statement for a
0/1-valued `X` is recovered as the companion bridge that rewrites `X` to the indicator of
`{ω | X ω = 1}`; the finiteness of `E[X]` for a bounded 0/1-valued `X` on a probability measure is
recorded separately. The canonical indicator owner is exposed in the reuse block at the end of the
file.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Theorem 8.4.4 (1) (printed Theorem 8.16). If `X` is a 0/1-valued random variable — measurable
and taking only the values `0` and `1`, so that `X =ᵐ[μ] {ω | X ω = 1}.indicator 1` — then
`E[X] = P[X = 1]`, i.e. `μ[X] = μ.real {ω | X ω = 1}`. Here `μ[X] = ∫ x, X x ∂μ` is the
expectation `E[X]` (Bochner integral against the probability measure `μ`), and
`μ.real {ω | X ω = 1}` is the event probability `P[X = 1]`. The `AEStronglyMeasurable` hypothesis
makes the Bochner integral well-defined. -/
theorem integral_eq_measureReal_zero_one_valued (X : Ω → ℝ)
    (hX01 : X =ᵐ[μ] {ω | X ω = 1}.indicator 1) (hX : AEStronglyMeasurable X μ) :
    μ[X] = μ.real {ω | X ω = 1} := by
  have hEvent : NullMeasurableSet {ω | X ω = 1} μ :=
    hX.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton (1 : ℝ))
  rw [integral_congr_ae hX01, integral_indicator₀ hEvent]
  change (∫ _ in {ω | X ω = 1}, (1 : ℝ) ∂μ) = μ.real {ω | X ω = 1}
  rw [setIntegral_const, smul_eq_mul, mul_one]

/-- Theorem 8.4.4 (2) (printed Theorem 8.16), finiteness side condition. If `X` is a 0/1-valued
random variable (`X =ᵐ[μ] {ω | X ω = 1}.indicator 1`) on a probability space `(Ω, μ)`, `X`
is integrable, i.e. `E[X]` is finite. This records that the expectation in the identity
`E[X] = P[X = 1]` is well-defined by boundedness and the finiteness of the probability measure
`μ`. -/
theorem integrable_zero_one_valued (X : Ω → ℝ)
    (hX01 : X =ᵐ[μ] {ω | X ω = 1}.indicator 1) (hX : AEStronglyMeasurable X μ) :
    Integrable X μ := by
  refine Integrable.of_bound hX 1 ?_
  filter_upwards [hX01] with ω hω
  rw [hω, Set.indicator]
  split <;> simp

/-- The printed Theorem 8.15, expressed using the source's finite expectation. -/
theorem source_expectation_product_of_independent {A : Type*} [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (p : PMF A) (X Y : A → ℝ) (hXY : IndepFun X Y p.toMeasure) :
    ProbabilityTheory.PMF.expectation p (fun a ↦ X a * Y a) =
      ProbabilityTheory.PMF.expectation p X * ProbabilityTheory.PMF.expectation p Y := by
        have h (f : A → ℝ) : ProbabilityTheory.PMF.expectation p f = ∫ a, f a ∂p.toMeasure := by
          rw [ProbabilityTheory.PMF.expectation, p.integral_eq_sum]
          simp only [smul_eq_mul, mul_comm]
        simp only [h]
        exact hXY.integral_fun_mul_eq_mul_integral
          (measurable_of_finite X).aestronglyMeasurable (measurable_of_finite Y).aestronglyMeasurable

end

/-
Canonical reuse block: the general owner of the expectation of a 0/1-valued random variable. The
first line is the exact indicator form this item formalizes,
`∫ x, s.indicator 1 x ∂μ = μ.real s`
— and the second line transfers integrability between an indicator and restriction to its set.
-/
#check @MeasureTheory.integral_indicator_one
#check @MeasureTheory.integrable_indicator_iff
