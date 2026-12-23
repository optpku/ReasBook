/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import ReasLib.Optimization.Algorithms.GradientDescent.QuarticSaddle

open Filter

/- The planar quartic is f(x₁, x₂) = (1 / 2) x₁² + (1 / 4) x₂⁴ - (1 / 2) x₂².
Its gradient, trajectory, and stationary-point behavior are available through the shared
quartic objective. Proposition 1.6.12 gives the coordinate formulas for the gradient and
Hessian and classifies the stationary points. -/
#check (_root_.QuarticSaddle.objective : EuclideanSpace ℝ (Fin 2) → ℝ)

#check (_root_.QuarticSaddle.unit_step_tendsto_origin :
  Tendsto
    (gradient_method QuarticSaddle.objective (fun _ : ℕ ↦ (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)))
    atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))))

#check (_root_.QuarticSaddle.origin_hasGradientAt_zero :
  HasGradientAt QuarticSaddle.objective 0 (0 : EuclideanSpace ℝ (Fin 2)))

#check (_root_.QuarticSaddle.origin_not_isLocalMin :
  ¬ IsLocalMin QuarticSaddle.objective (0 : EuclideanSpace ℝ (Fin 2)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Example_1_6_11.lean:
Unit gradient steps from (1, 0) reach the origin, which is stationary and is not a local
minimum. -/
#check (_root_.QuarticSaddle.unit_step_tendsto_nonminimizing_stationary_point :
  Tendsto
    (gradient_method QuarticSaddle.objective (fun _ : ℕ ↦ (1 : ℝ))
      (EuclideanSpace.single 0 (1 : ℝ)))
    atTop (nhds (0 : EuclideanSpace ℝ (Fin 2))) ∧
    HasGradientAt QuarticSaddle.objective 0 (0 : EuclideanSpace ℝ (Fin 2)) ∧
    ¬ IsLocalMin QuarticSaddle.objective (0 : EuclideanSpace ℝ (Fin 2)))
