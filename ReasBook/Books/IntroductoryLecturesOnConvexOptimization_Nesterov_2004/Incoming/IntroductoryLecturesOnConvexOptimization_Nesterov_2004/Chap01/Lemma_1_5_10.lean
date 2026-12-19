/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import ReasLib.Analysis.Convex.GradientModel

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_5_10.lean
For a function in the textbook class `C^{1,1}_L(ℝⁿ)`, the first-order Taylor remainder at
`x` along `y - x` is bounded in absolute value by `(L / 2) ‖y - x‖²`. The same error bound
gives quadratic upper and lower bounds for `f y`. The statements below use a real Hilbert
space. Specializing to `EuclideanSpace ℝ (Fin n)` recovers the textbook formulation. -/
#check (_root_.ReasLib.Analysis.Convex.abs_sub_gradientAffineModel_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}, ContDiff ℝ 1 f → LipschitzWith L (∇ f) → ∀ x y : E,
    |f y - firstOrderTaylorModelAt f x y| ≤ ((L : ℝ) / 2) * ‖y - x‖ ^ 2)

#check (_root_.taylor_upper_bound_of_contDiffOne_withLipschitzGradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}, ContDiff ℝ 1 f → LipschitzWith L (∇ f) → ∀ x y : E,
    f y ≤ firstOrderTaylorModelAt f x y + ((L : ℝ) / 2) * ‖y - x‖ ^ 2)

#check (_root_.ReasLib.Analysis.Convex.gradientAffineModel_sub_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}, ContDiff ℝ 1 f → LipschitzWith L (∇ f) → ∀ x y : E,
    f y ≥ firstOrderTaylorModelAt f x y - ((L : ℝ) / 2) * ‖y - x‖ ^ 2)
