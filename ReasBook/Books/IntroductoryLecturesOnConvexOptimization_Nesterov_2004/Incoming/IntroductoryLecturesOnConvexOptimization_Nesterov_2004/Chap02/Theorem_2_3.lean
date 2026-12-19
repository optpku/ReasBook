/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_4
import ReasLib.Analysis.Convex.ContDiff.Gradient

universe u

open scoped ConvexC1

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_3.lean
Theorem 2.3 characterizes convexity by monotonicity of the within-set gradient. The first-order
lower tangent inequality connects the two conditions under within-set differentiability.
The textbook Euclidean theorem is the finite-dimensional specialization of the real Hilbert-space
criterion. Its `C¹` formulation uses the textbook class `𝓕¹(Q)` of continuously differentiable
convex functions. -/
#check (_root_.convexOn_iff_gradientWithinMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    Convex ℝ Q → DifferentiableOn ℝ f Q → (ConvexOn ℝ Q f ↔ GradientWithinMonotoneOn Q f))

#check (_root_.GradientWithinMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    Set E → (E → ℝ) → Prop)

#check (_root_.ConvexOn.gradient_monotone :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    ConvexOn ℝ Q f → DifferentiableOn ℝ f Q → GradientWithinMonotoneOn Q f)

#check (_root_.ConvexOn.of_gradientWithin_monotone :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    Convex ℝ Q → DifferentiableOn ℝ f Q → GradientWithinMonotoneOn Q f → ConvexOn ℝ Q f)

#check (_root_.convexC1On_iff_gradientWithinMonotoneOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    Convex ℝ Q → (f ∈ 𝓕¹(Q) ↔ ContDiffOn ℝ 1 f Q ∧ GradientWithinMonotoneOn Q f))
