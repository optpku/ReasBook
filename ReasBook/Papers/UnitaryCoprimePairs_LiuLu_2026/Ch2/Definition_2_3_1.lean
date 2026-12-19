/-
Authors: Yankun Wang
-/

module

public import UnitaryCoprimePairs_LiuLu_2026.Ch2.Definition_2_3_1_ProbabilityMetric

open MeasureTheory ProbabilityMetric

/-! Definition 2.3.1. For probability laws `μ`, `ν` on `ℝ` with respective
distribution functions and a family `H` of test functions `ℝ → ℝ`, the
probability metric is
`d_H μ ν = sup { |∫ h ∂μ - ∫ h ∂ν| | h ∈ H }`.

The laws are represented by `ProbabilityMeasure ℝ` (random variables are
reduced to their laws); the supremum is `sSup` and each integral is the Bochner
integral.  No boundedness, continuity, or measurability condition is imposed on
`H`.  The defining notion and its supremum formula are
`ProbabilityMetric.probabilityMetric` and
`ProbabilityMetric.probabilityMetric_eq_sSup`. -/
