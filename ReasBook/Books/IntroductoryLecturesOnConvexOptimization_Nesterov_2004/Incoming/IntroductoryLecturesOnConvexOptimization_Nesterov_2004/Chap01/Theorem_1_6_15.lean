/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_5_12
import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import ReasLib.Optimization.Algorithms.GradientDescent.LocalConvergence

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_6_15.lean
Local linear convergence of the fixed-step gradient method in the open ball of radius
`2 * μ / M` around a stationary point with Hessian quadratic bounds. -/
#check (_root_.GradientDescent.local_linear_rate_of_lipschitz_hessian :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {μ L : ℝ} {M : NNRealˣ} {f : E → ℝ} {xStar x0 : E},
      f ∈ C22[(M : NNReal)] →
      (∀ z : E, μ * ‖z‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar z) z) →
      (∀ z : E, inner ℝ (hessian f xStar z) z ≤ L * ‖z‖ ^ (2 : ℕ)) →
      ∇ f xStar = 0 →
      ‖x0 - xStar‖ < 2 * μ / (M : ℝ) →
      HasGeometricRateOfConvergence
        (fun k : ℕ ↦ ‖gradient_method f (fun _ ↦ 2 / (L + μ)) x0 k - xStar‖)
        (2 * μ / (L + 3 * μ))
        ((2 * μ / (M : ℝ)) * ‖x0 - xStar‖ /
          (2 * μ / (M : ℝ) - ‖x0 - xStar‖)))
