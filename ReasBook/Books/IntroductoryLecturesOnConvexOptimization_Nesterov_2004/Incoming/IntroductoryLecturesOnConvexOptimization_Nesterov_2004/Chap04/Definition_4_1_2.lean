/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_7
import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_2.lean
Definition 4.1.2. On an open convex set `𝓕` in a complete real inner-product space,
a twice continuously differentiable real-valued function has an `L`-Lipschitz Hessian
when its Hessian map is `L`-Lipschitz with respect to the ambient norm and the induced
operator norm. The Euclidean case `𝓕 ⊆ ℝⁿ` specializes `E` to `EuclideanSpace ℝ (Fin n)`.
A global Hessian Lipschitz bound for a C² function restricts to any such set. The local
condition gives continuity of the Hessian on `𝓕`, pointwise C² regularity there, and the
operator-norm bound `‖∇² f(x) - ∇² f(y)‖ ≤ L ‖x - y‖` for points in `𝓕`. -/
#check (@_root_.HessianLipschitzOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    NNReal → Set E → (E → ℝ) → Prop)
