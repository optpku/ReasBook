/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.Moments.ZeroOneExpectation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Notation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_3

/-!
# Theorem 8.4.4: expectation of a 0/1-valued random variable

The source (labelled `Theorem 8.16` inside §8.4, "Expectation and variance") states: if `X` is a
0/1-valued random variable on a finite sample space with distribution `p`, then `E[X] = P[X = 1]`.

The finite statement is the chapter's primary form: `E[X]` is `PMF.expectation p X`, the weighted
sum of Definition 8.4.1, and `P[X = 1]` is the real point mass `(p.toMeasure (rvEvent X 1)).toReal`
of the event "`X = 1`" of Definition 8.3.1. The reusable owner of the identity is
`ProbabilityTheory.PMF.expectation_eq_measureReal_zero_one`. The measure-level form
`μ[X] = μ.real {ω | X ω = 1}` is owned by Theorem 8.4.3 and is not redeclared here. The canonical
indicator owner `MeasureTheory.integral_indicator_one` and the reuse owners are exposed in the
reuse block at the end of the file.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/- Theorem 8.4.4 (source "Theorem 8.16"): if `X : Ω → ℝ` takes only the values `0` and `1`,
then its expectation `E[X] = PMF.expectation p X` equals the probability `P[X = 1]` of the
event `rvEvent X 1`, read as the real point mass `(p.toMeasure (rvEvent X 1)).toReal`, where
`p.toMeasure` is the distribution of Definition 8.3.1. -/
#check (expectation_eq_measureReal_zero_one :
  ∀ (p : PMF Ω) (X : Ω → ℝ), (∀ ω, X ω = 0 ∨ X ω = 1) →
    expectation p X = (p.toMeasure (rvEvent X 1)).toReal)

end PMF

end ProbabilityTheory

/-
Canonical reuse block: the indicator form `∫ x, s.indicator 1 x ∂μ = μ.real s` owned by mathlib,
the chapter's finite-to-measure expectation bridge `PMF.expectation_eq_integral`, and the
measure-level 0/1-valued identity owned by Theorem 8.4.3, together with the Definition 8.3.1
bridge identifying `p.toMeasure (rvEvent X 1)` with `(p.map X) 1`.
-/
#check @MeasureTheory.integral_indicator_one
#check @PMF.expectation_eq_integral
#check @integral_eq_measureReal_zero_one_valued
#check @ProbabilityTheory.toMeasure_rvEvent_eq_map_apply
