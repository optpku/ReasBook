/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_27
import ReasLib.Analysis.Calculus.LogSumExp

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_5_2_Stable_Log_Sum_Exp_Shift_Trick.lean
Text 6.1.5.2-Stable Log-Sum-Exp Shift Trick: if `v` is obtained by subtracting the maximal
coordinate `coordinateMaximum u` from every component of `u`, then the scaled log-sum-exp
potential satisfies the stable identity
`η μ u = coordinateMaximum u + η μ (centeredByCoordinateMaximum u)`. -/
#check (_root_.eta_eq_coordinateMaximum_add_eta_centered : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ (Fin m)),
    η μ u = coordinateMaximum u + η μ (centeredByCoordinateMaximum u))

/- Each coordinate of `u` is bounded above by its maximal coordinate. -/
#check (_root_.le_coordinateMaximum : ∀ {m : ℕ} [NeZero m]
  (u : EuclideanSpace ℝ (Fin m)) (j : Fin m), u j ≤ coordinateMaximum u)

/- The finite maximum of the coordinates of `u` is attained at some index. -/
#check (_root_.coordinateMaximum_exists_eq_apply : ∀ {m : ℕ} [NeZero m]
  (u : EuclideanSpace ℝ (Fin m)), ∃ j : Fin m, coordinateMaximum u = u j)

/- Every coordinate of the vector centered by its maximal coordinate is nonpositive. -/
#check (_root_.centeredByCoordinateMaximum_nonpos : ∀ {m : ℕ} [NeZero m]
  (u : EuclideanSpace ℝ (Fin m)) (j : Fin m), centeredByCoordinateMaximum u j ≤ 0)

/- The vector centered by its maximal coordinate has at least one zero coordinate. -/
#check (_root_.centeredByCoordinateMaximum_exists_eq_zero : ∀ {m : ℕ} [NeZero m]
  (u : EuclideanSpace ℝ (Fin m)), ∃ j : Fin m, centeredByCoordinateMaximum u j = 0)

/- Subtracting the maximal coordinate from every component preserves the gradient of the scaled
log-sum-exp potential, so the same stable shift trick applies to gradient computation. -/
#check (_root_.gradient_eta_eq_gradient_eta_centered : ∀ {m : ℕ} [NeZero m]
  (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ (Fin m)),
    ∇ (η μ) u = ∇ (η μ) (centeredByCoordinateMaximum u))
