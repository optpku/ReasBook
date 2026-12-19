/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_3_2
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory
namespace ProbabilityMetric

/-- The half-line test integral is the actual CDF value. -/
theorem integral_halfLineIndicator (μ : ProbabilityMeasure ℝ) (x : ℝ) :
    integralAsMeasure μ (halfLineIndicator x) = (μ : Measure ℝ).real (Set.Iic x) := by
  have h : halfLineIndicator x = (Set.Iic x).indicator (fun _ : ℝ ↦ (1:ℝ)) := by
    funext y
    simp [halfLineIndicator,Set.indicator,Set.mem_Iic]
  rw [h,integralAsMeasure]
  exact integral_indicator_one measurableSet_Iic

/-- Full CDF-supremum bridge for the original probability-metric definition. -/
theorem source_kolmogorovCDFStatement : KolmogorovCDFStatement := by
  intro μ ν
  unfold kolmogorovMetric probabilityMetric
  congr 1
  ext r
  constructor
  · rintro ⟨h,⟨x,rfl⟩,hr⟩
    refine ⟨x,?_⟩
    rw [integral_halfLineIndicator,integral_halfLineIndicator] at hr
    exact hr.symm
  · rintro ⟨x,rfl⟩
    refine ⟨halfLineIndicator x,⟨x,rfl⟩,?_⟩
    rw [integral_halfLineIndicator,integral_halfLineIndicator]

end ProbabilityMetric
