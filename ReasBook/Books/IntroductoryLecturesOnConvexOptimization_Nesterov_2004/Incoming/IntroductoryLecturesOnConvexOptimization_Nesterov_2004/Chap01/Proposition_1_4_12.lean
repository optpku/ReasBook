/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_11
import ReasLib.Analysis.Calculus.Gradient.LineDeriv

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_4_12.lean
Proposition 1.4.12. At a point with nonzero gradient, the negative normalized gradient lies
on the unit sphere and minimizes the directional derivative over unit directions.
At a point of Fréchet differentiability, both the line derivative and the right derivative at
zero of the directional slice from Definition 1.4.11 equal `fderiv ℝ f xBar s`.
A nonzero gradient ensures this differentiability. -/
#check (_root_.isMinOn_lineDeriv_unitSphere_neg_normalize_gradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xBar : E}, ∇ f xBar ≠ 0 →
      -NormedSpace.normalize (∇ f xBar) ∈ Metric.sphere (0 : E) 1 ∧
        IsMinOn (lineDeriv ℝ f xBar) (Metric.sphere (0 : E) 1)
          (-NormedSpace.normalize (∇ f xBar)))

#check (_root_.neg_norm_gradient_le_lineDeriv_of_mem_unitSphere :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xBar s : E}, DifferentiableAt ℝ f xBar → s ∈ Metric.sphere (0 : E) 1 →
      -‖∇ f xBar‖ ≤ lineDeriv ℝ f xBar s)

#check (_root_.lineDeriv_neg_normalize_gradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xBar : E}, ∇ f xBar ≠ 0 →
      lineDeriv ℝ f xBar (-NormedSpace.normalize (∇ f xBar)) = -‖∇ f xBar‖)
