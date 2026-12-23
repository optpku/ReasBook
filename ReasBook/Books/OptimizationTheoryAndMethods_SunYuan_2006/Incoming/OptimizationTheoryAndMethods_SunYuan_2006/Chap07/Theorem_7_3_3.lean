/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import ReasLib.Optimization.LeastSquares.TrustRegion

open Matrix

-- The regularized normal equation gives a multiplier certificate for the least-squares
-- trust region whose radius is the norm of the step.

#check (_root_.LevenbergMarquardt.multiplier_self_of_normalEquation :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ)
    (sk : EuclideanSpace ℝ (Fin n)), 0 < μ →
    (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec sk = -(Jᵀ.mulVec r) →
    IsLevenbergMarquardtTrustRegionMultiplier J r ‖sk‖ sk μ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_3.lean
If the damping parameter is positive and the step solves the regularized normal equation,
the step globally minimizes half the squared Euclidean residual norm on the closed ball
centered at zero with radius equal to the step norm. -/
#check (_root_.LevenbergMarquardt.isMinOn_ball_of_normalEquation :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (μ : ℝ)
    (sk : EuclideanSpace ℝ (Fin n)), 0 < μ →
    (Jᵀ * J + μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec sk = -(Jᵀ.mulVec r) →
    IsMinOn
      (fun s : EuclideanSpace ℝ (Fin n) ↦
        ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
      (Metric.closedBall 0 ‖sk‖) sk)
