/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_7_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_3
import ReasLib.Optimization.Algorithms.Newton.LocalConvergence

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_7_7.lean
Theorem 1.7.7. On a finite-dimensional real Hilbert space, suppose that `f` is twice
continuously differentiable with an `M`-Lipschitz Hessian, `xStar` is stationary, and the Hessian
at `xStar` dominates `μ I` for `μ > 0`. The Newton orbit for `∇ f = 0` starts at `x0` in the
closed ball of radius `2 μ / (3 M)`. Nonsingularity on this ball makes each Newton step
well defined, and the one-step estimate keeps the orbit in the same closed ball. Every iterate
has nonsingular Hessian and the next error is bounded by `M` times the squared current error
divided by twice the remaining curvature margin. The positivity of `M` is encoded by
`M : NNRealˣ`. The closed-ball iteration uses `NewtonSystem.AdmissiblePoint` and
`NewtonSystem.step`, with no global closure premise.
-/
#check (_root_.Newton.localOrbit_mem_ball_and_quadratic_error_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ : ℝ} {M : NNRealˣ} {f : E → ℝ} {xStar x0 : E}
    (hμ : 0 < μ) (hf : f ∈ C22[M]) (hgrad : ∇ f xStar = 0)
    (hHstar : (fderiv ℝ (∇ f) xStar - μ • (1 : E →L[ℝ] E)).IsPositive)
    (hx0 : ‖x0 - xStar‖ ≤ Newton.localRadius μ M),
    let traj := Newton.localOrbit hμ hf hgrad hHstar hx0
    (∀ k, ‖traj k - xStar‖ ≤ Newton.localRadius μ M) ∧
      (∀ k, (fderiv ℝ (∇ f) (traj k)).det ≠ 0) ∧
      ∀ k, ‖traj (k + 1) - xStar‖ ≤
        ((M : ℝ) * ‖traj k - xStar‖ ^ (2 : ℕ)) /
          (2 * (μ - (M : ℝ) * ‖traj k - xStar‖)))

#check _root_.Newton.localRadius
#check _root_.Newton.localRadius_def
#check _root_.Newton.hessian_det_ne_zero_of_mem_localBall
#check _root_.Newton.localPoint
#check _root_.Newton.localStep_mem_ball_and_quadratic_error_bound
#check _root_.Newton.localMethod
#check _root_.Newton.localOrbit
#check _root_.Newton.localOrbit_mem_ball
#check _root_.Newton.localOrbit_zero
#check _root_.Newton.localOrbit_succ
