/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_10
import ReasLib.Optimization.Algorithms.GradientDescent.Descent

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_6_6.lean
Lemma 1.6.6 specializes the quadratic upper Taylor model from Lemma 1.5.10 to the
antigradient trial point `x - h • ∇ f x`. The affine term contributes `-h * ‖∇ f x‖ ^ 2`,
and the squared displacement contributes `h ^ 2 * ‖∇ f x‖ ^ 2` to the quadratic remainder
before multiplication by `L / 2`. This gives the one-step bound
`f (x - h ∇ f x) ≤ f x - h (1 - L h / 2) ‖∇ f(x)‖²`.
Specializing the real Hilbert space `E` to `EuclideanSpace ℝ (Fin n)` recovers the textbook
formulation on `ℝⁿ`. -/
#check (_root_.gradient_step_value_decrease_of_contDiffOne_withLipschitzGradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ},
    ContDiff ℝ 1 f → LipschitzWith L (∇ f) → ∀ (x : E) (h : ℝ),
      f (x - h • ∇ f x) ≤
        f x - (h * (1 - ((L : ℝ) * h) / 2)) * ‖∇ f x‖ ^ (2 : ℕ))
