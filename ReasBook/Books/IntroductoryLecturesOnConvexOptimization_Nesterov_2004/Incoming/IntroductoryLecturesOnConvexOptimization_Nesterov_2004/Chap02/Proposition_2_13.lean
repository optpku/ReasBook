/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_13

import ReasLib.Analysis.Convex.QuadraticRegularization.Optimality

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_13.lean
Proposition 2.13 is the Euclidean specialization at `E := EuclideanSpace ℝ (Fin n)`.
In the source setting, `f` is convex and `δ` is positive. The first-order balance uses
differentiability of `f` at the supplied minimizer of the regularized objective.
-/
#check (_root_.gradient_add_quadratic_regularization_eq_zero_of_isMinOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (δ : ℝ) (x0 xδStar : E),
    DifferentiableAt ℝ f xδStar →
    IsMinOn (quadraticallyRegularizedObjective f δ x0) Set.univ xδStar →
    ∇ f xδStar + δ • (xδStar - x0) = 0)
