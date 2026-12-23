/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.Gradient.LevelSet
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_4_10.lean
Lemma 1.4.10. If a real-valued function is differentiable at `xbar`, its gradient there is
orthogonal to every unit tangent direction to the level set through `xbar`. Along a sequence
on the level set converging to `xbar`, the affine-approximation remainder divided by the
secant length tends to zero. Level-set equality makes the gradient pairing with the normalized
secants the negative of that quotient, so continuity gives the orthogonality at the limit.
-/
#check (_root_.inner_gradient_eq_zero_of_mem_levelSetTangentDirections :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xbar s : E},
    DifferentiableAt ℝ f xbar → s ∈ levelSetTangentDirections f xbar →
      inner ℝ (∇ f xbar) s = 0)
