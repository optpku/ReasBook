/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Data.ENNReal.Real
public import Mathlib.Data.Fintype.Card

/-!
# Expectations are Lipschitz in statistical distance on `[0, t]` (Exercise 8.8.9)

The source exercise (EXERCISE 8.66) states: if random variables `X` and `Y` take values in the
interval `[0, t]`, then `|E[X] - E[Y]| ≤ t · Δ[X; Y]`.

Random variables are modeled, as in the surrounding §8.8 items, as functions `X Y : Ω → S` on a
finite sample space with law `P : PMF Ω`, where `S` is a finite type with a coercion to `ℝ`.
`E[X]` is read as the Bochner integral `∫ ω, (X ω : ℝ) ∂P.toMeasure` against the law `P`
(equal to the finite weighted sum `∑ ω, (P ω).toReal * X ω`), and `Δ[X; Y]` is the statistical
distance `PMF.statisticalDistance` of the pushed-forward laws `P.map X` and `P.map Y`.
The interval `[0, t]` is carried by the hypothesis `(X ω : ℝ) ∈ Set.Icc (0 : ℝ) t`,
and likewise for `Y`.
-/

open MeasureTheory ProbabilityTheory ENNReal

public section

universe u v

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} {S : Type v}

/-- Exercise 8.8.9 (EXERCISE 8.66): if random variables `X` and `Y` on a finite sample space with
law `P : PMF Ω` take values in a finite type `S` with a coercion to `ℝ`, and both take values in
the interval `[0, t]`, then the absolute difference of their expectations is at most `t` times
their statistical distance:
`|∫ ω, (X ω : ℝ) ∂P.toMeasure - ∫ ω, (Y ω : ℝ) ∂P.toMeasure| ≤ t * Δ[X; Y]`,
where `Δ[X; Y] = (P.map X).statisticalDistance (P.map Y)`. -/
theorem statisticalDistance_map_expectation_le [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
    [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S] (P : PMF Ω) [Coe S ℝ]
    (hvalues : Function.Injective (fun s : S => (s : ℝ))) (X Y : Ω → S) (t : ℝ) (hX : ∀ ω, (X ω : ℝ) ∈ Set.Icc (0 : ℝ) t)
    (hY : ∀ ω, (Y ω : ℝ) ∈ Set.Icc (0 : ℝ) t) :
    |∫ ω, (X ω : ℝ) ∂P.toMeasure - ∫ ω, (Y ω : ℝ) ∂P.toMeasure|
      ≤ t * (P.map X).statisticalDistance (P.map Y) :=
  sorry

end PMF

end ProbabilityTheory
