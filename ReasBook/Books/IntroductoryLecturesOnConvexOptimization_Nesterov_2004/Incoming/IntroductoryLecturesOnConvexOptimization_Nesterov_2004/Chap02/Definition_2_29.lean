/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

/-
The disk `Q₁` in `EuclideanSpace ℝ (Fin 2)` is `Metric.closedBall e₁ 1`, where `e₁ = (1, 0)`.
`Metric.mem_closedBall` and `dist_eq_norm` give the norm-form membership criterion
`mem_Q₁_iff`. The disk is convex by `convex_closedBall`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_29.lean -/
/-- Definition 2.29: `Q₁` is the closed Euclidean unit disk in `ℝ²` centered at `e₁ = (1, 0)`.
-/
def Q₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (PiLp.single 2 (0 : Fin 2) (1 : ℝ)) (1 : ℝ)

/-- Membership in `Q₁` is equivalent to the textbook norm inequality `‖x - e₁‖ ≤ 1`. -/
-- Proof sketch: unfold `Q₁`, rewrite membership in the closed ball using
-- `Metric.mem_closedBall`, and then identify the metric distance with the Euclidean norm via
-- `dist_eq_norm`.
theorem mem_Q₁_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ Q₁ ↔ ‖x - PiLp.single 2 (0 : Fin 2) (1 : ℝ)‖ ≤ (1 : ℝ) := by
  simp [Q₁, Metric.mem_closedBall, dist_eq_norm]

attribute [simp] mem_Q₁_iff
