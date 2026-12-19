/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Probability metrics from a family of test functions

For probability laws `μ`, `ν` on `ℝ` and a family `H` of test functions, the
associated probability metric is the supremum over `h ∈ H` of the absolute
difference `|∫ h ∂μ - ∫ h ∂ν|` of the two integrals.

This is the test-function metric of Stein's method.  The Kolmogorov metric
(indicator tests of half-lines) and the Wasserstein metric (`1`-Lipschitz tests)
are the two standard test families treated in Definition 2.3.2.
-/

open MeasureTheory

@[expose] public section

namespace ProbabilityMetric

/-- The Bochner integral `∫ x, h x ∂μ` of the test function `h` against the
probability law `μ`, viewed as a measure on `ℝ`. -/
noncomputable def integralAsMeasure (μ : ProbabilityMeasure ℝ) (h : ℝ → ℝ) : ℝ :=
  ∫ x, h x ∂(μ : Measure ℝ)

/-- The normal form of `integralAsMeasure`. -/
theorem integralAsMeasure_def (μ : ProbabilityMeasure ℝ) (h : ℝ → ℝ) :
    integralAsMeasure μ h = ∫ x, h x ∂(μ : Measure ℝ) :=
  rfl

/-- The set of absolute differences `|∫ h ∂μ - ∫ h ∂ν|` over the test functions
`h ∈ H`. -/
def integralDifferenceSet (H : Set (ℝ → ℝ)) (μ ν : ProbabilityMeasure ℝ) : Set ℝ :=
  {r : ℝ | ∃ h ∈ H, r = |integralAsMeasure μ h - integralAsMeasure ν h|}

/-- The test-function metric: `probabilityMetric H μ ν` is the supremum of
`|∫ h ∂μ - ∫ h ∂ν|` over `h ∈ H`. -/
noncomputable def probabilityMetric (H : Set (ℝ → ℝ)) (μ ν : ProbabilityMeasure ℝ) : ℝ :=
  sSup (integralDifferenceSet H μ ν)

/-- The defining formula for the test-function metric. -/
theorem probabilityMetric_def (H : Set (ℝ → ℝ)) (μ ν : ProbabilityMeasure ℝ) :
    probabilityMetric H μ ν = sSup (integralDifferenceSet H μ ν) :=
  rfl

/-- Membership form of the defining formula: `probabilityMetric H μ ν` is the
supremum of the absolute integral differences over the test functions in `H`. -/
theorem probabilityMetric_eq_sSup (H : Set (ℝ → ℝ)) (μ ν : ProbabilityMeasure ℝ) :
    probabilityMetric H μ ν =
      sSup {r : ℝ |
        ∃ h ∈ H, r = |integralAsMeasure μ h - integralAsMeasure ν h|} :=
  rfl

/-- Each test function in `H` gives a lower bound for the test-function metric,
provided the family of absolute integral differences is bounded above. -/
theorem le_probabilityMetric (H : Set (ℝ → ℝ)) (μ ν : ProbabilityMeasure ℝ)
    (hbdd : BddAbove (integralDifferenceSet H μ ν)) (h : ℝ → ℝ) (hh : h ∈ H) :
    |integralAsMeasure μ h - integralAsMeasure ν h| ≤ probabilityMetric H μ ν :=
  le_csSup hbdd ⟨h, hh, rfl⟩

end ProbabilityMetric

end
