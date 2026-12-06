/-
Authors: Yankun Wang
-/

module
public import Mathlib.Probability.ProductMeasure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_2_2

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace AntStatements.Ch9

/-- An alternative common execution space is an infinite tape of independent
fair bits. A prescribed finite prefix has the same weight as the source's
finite-horizon path. -/
def sourceInfiniteFairBits : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ => (PMF.uniformOfFintype Bool).toMeasure)

theorem sourceInfiniteFairBits_prefix (w : List Bool) :
    sourceInfiniteFairBits {tape | ∀ i : Fin w.length, tape i.val = w[i.val]} =
      (2 : ℝ≥0∞)^(-(w.length : ℤ)) := by sorry

alias sourceFiniteHorizonAlternative := source_finite_horizon_limits

end AntStatements.Ch9
