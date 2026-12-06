/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Probability.Notation
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_4_3
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1

/-!
# Expectation of a `0/1`-valued random variable

For a probability distribution `p` on a finite sample space and a real-valued function `X` that
takes only the values `0` and `1`, the expectation `E[X] = PMF.expectation p X` equals the
probability `P[X = 1]` of the event `rvEvent X 1`, read as the real point mass
`(p.toMeasure (rvEvent X 1)).toReal`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

public noncomputable section

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- The expectation of a real-valued function `X : Ω → ℝ` taking only the values `0` and `1`,
with respect to a probability distribution `p` on a finite sample space, equals the probability
`P[X = 1]` of the event `rvEvent X 1`, i.e. the real point mass
`(p.toMeasure (rvEvent X 1)).toReal`. -/
theorem expectation_eq_measureReal_zero_one (p : PMF Ω) (X : Ω → ℝ)
    (hX : ∀ ω, X ω = 0 ∨ X ω = 1) :
    expectation p X = (p.toMeasure (rvEvent X 1)).toReal := by
  calc
    expectation p X = ∫ ω, X ω ∂p.toMeasure := by
      rw [expectation, p.integral_eq_sum]
      simp only [smul_eq_mul, mul_comm]
    _ = (p.toMeasure (rvEvent X 1)).toReal := by
      change (∫ ω, X ω ∂p.toMeasure) = p.toMeasure.real {ω | X ω = 1}
      refine integral_eq_measureReal_zero_one_valued X (Filter.Eventually.of_forall ?_)
        (measurable_of_finite X).aestronglyMeasurable
      intro ω
      rcases hX ω with hω | hω <;> simp [Set.indicator, hω]

end PMF

end ProbabilityTheory
