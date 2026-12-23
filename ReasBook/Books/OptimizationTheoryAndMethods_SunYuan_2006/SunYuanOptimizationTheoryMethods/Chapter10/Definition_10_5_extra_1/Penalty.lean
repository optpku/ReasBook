/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_5_extra_1

open scoped BigOperators

noncomputable section

section Chapter10Definition105Extra1Penalty

variable {n m : ℕ}

/-- When the diagonal penalty vector in `(10.5.3)` has all entries equal to the same scalar `σ`,
`equalitySmoothExactPenaltyFunction` specializes to `simpleSmoothExactPenaltyFunction`. -/
theorem equalitySmoothExactPenaltyFunction_eq_simpleSmoothExactPenaltyFunction
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (multiplierEstimate c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (σ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    equalitySmoothExactPenaltyFunction f multiplierEstimate c (constantConstraintPoint σ) x =
      simpleSmoothExactPenaltyFunction f multiplierEstimate c σ x := by
  -- With a constant diagonal penalty, the weighted sum becomes `σ * ‖c x‖²`.
  rw [equalitySmoothExactPenaltyFunction_apply, simpleSmoothExactPenaltyFunction_apply]
  simp only [one_div, add_right_inj]
  rw [constantConstraintPoint_def, EuclideanSpace.real_norm_sq_eq]
  rw [← Finset.mul_sum]
  ring

end Chapter10Definition105Extra1Penalty
