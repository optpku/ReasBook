/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.Newton.EuclideanLocalConvergence

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_0_5.lean
Theorem 5.0.5 specializes the Chapter 1 local Newton convergence theorem to real Euclidean
space. For a twice continuously differentiable function with an `M`-Lipschitz Hessian,
`M > 0`, the matrix lower bound `μ I ≤ ∇² f(xStar)` at a critical point with `μ > 0`
gives the corresponding operator lower bound. The canonical Newton orbit started within
distance `2 μ / (3 M)` of `xStar` stays in that closed ball, has a nonsingular Hessian at
every iterate, and satisfies the quadratic one-step error estimate.
-/
#check (_root_.Newton.localOrbit_mem_ball_and_quadratic_error_bound_of_posSemidef :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (xStar x0 : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} {M : NNRealˣ} (hf : f ∈ C22[M]) (hcrit : ∇ f xStar = 0) (hμ : 0 < μ)
    (hessian_lower : (ConvexAnalysis.hessian f xStar - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hx0 : ‖x0 - xStar‖ ≤ Newton.localRadius μ M),
    let traj := Newton.localOrbit hμ hf hcrit
      (by simpa only [hessian_def] using
        ConvexAnalysis.isPositive_hessian_sub_smul_one_of_posSemidef hessian_lower) hx0
    (∀ k, ‖traj k - xStar‖ ≤ Newton.localRadius μ M) ∧
      (∀ k, (_root_.hessian f (traj k)).det ≠ 0) ∧
      ∀ k, ‖traj (k + 1) - xStar‖ ≤
        ((M : ℝ) * ‖traj k - xStar‖ ^ (2 : ℕ)) /
          (2 * (μ - (M : ℝ) * ‖traj k - xStar‖)))
