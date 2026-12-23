/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.FirstOrder.Gradient

universe u

/- The first-order lower-support inequality for convex functions can use either an explicit
within-set gradient witness or the canonical within-set gradient at the feasible base point.
When the function is differentiable on the entire convex set, the inequality at every pair of
feasible points characterizes convexity. -/

#check (_root_.ConvexOn.lower_tangent_plane_of_hasGradientWithinAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    ConvexOn ℝ Q f → ∀ (x : E), x ∈ Q → ∀ (g : E), HasGradientWithinAt f g Q x →
      ∀ (y : E), y ∈ Q → f y ≥ f x + inner ℝ g (y - x))

#check (_root_.ConvexOn.lower_tangent_plane :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    ConvexOn ℝ Q f → ∀ (x : E), x ∈ Q → DifferentiableWithinAt ℝ f Q x →
      ∀ (y : E), y ∈ Q → f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x))

#check (_root_.convexOn_iff_lower_tangent_plane :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    Convex ℝ Q → DifferentiableOn ℝ f Q →
      (ConvexOn ℝ Q f ↔
        ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q →
          f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_2.lean
Definition 2.2: on a convex set `Q`, a `C¹` function is convex exactly when it lies above
each tangent plane determined by its within-set gradient. -/
#check (_root_.convexOn_iff_lower_tangent_plane_of_contDiffOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    Convex ℝ Q → ContDiffOn ℝ 1 f Q →
      (ConvexOn ℝ Q f ↔
        ∀ ⦃x⦄, x ∈ Q → ∀ ⦃y⦄, y ∈ Q →
          f y ≥ f x + inner ℝ (gradientWithin f Q x) (y - x)))
