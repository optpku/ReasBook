/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_2
import ReasLib.Optimization.Algorithms.TrustRegion.LeastSquares
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_4.Multiplier
import ReasLib.Optimization.LeastSquares.TrustRegion
import Mathlib
import Mathlib.Order.Filter.Extr

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_4.lean
For positive radius Δ, the step sk solves the constrained least-squares problem
`min (1 / 2) * ‖J s + r‖₂²` subject to `‖s‖ ≤ Δ` exactly when there is a multiplier
`μ ≥ 0` with `(Jᵀ * J + μ • 1).mulVec sk.ofLp = -(Jᵀ.mulVec r.ofLp)`,
`μ * (Δ - ‖sk‖) = 0`, and `‖sk‖ ≤ Δ`. The criterion specializes quadratic
trust-region optimality to the Euclidean affine residual `Matrix.toEuclideanLin J s + r`. -/
#check (_root_.LevenbergMarquardt.isMinOn_ball_iff_exists_multiplier :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m))
    (Δ : ℝ) (hΔ : 0 < Δ) (sk : EuclideanSpace ℝ (Fin n)),
    (sk ∈ Metric.closedBall 0 Δ ∧
      IsMinOn
        (fun s : EuclideanSpace ℝ (Fin n) ↦ ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ))
        (Metric.closedBall 0 Δ) sk) ↔
      ∃ μ : ℝ, IsLevenbergMarquardtTrustRegionMultiplier J r Δ sk μ)
