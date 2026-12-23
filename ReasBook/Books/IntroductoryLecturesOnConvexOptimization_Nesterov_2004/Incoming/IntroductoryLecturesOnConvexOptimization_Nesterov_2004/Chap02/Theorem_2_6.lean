/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5
import ReasLib.Analysis.Convex.SeminormSmooth.Hessian

open InnerProductSpace
open scoped SmoothConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_6.lean
Theorem 2.6 characterizes `𝓕[L, p]¹¹` for twice continuously differentiable functions.
The ambient space is a finite-dimensional real inner-product space, with the textbook
`ℝⁿ` as a special case. Whole-space convexity gives the lower Hessian quadratic-form
bound, while seminorm-controlled gradient smoothness gives the upper bound. Together
the bounds recover convexity and the smoothness estimate. -/
#check (@_root_.convexC1SeminormSmooth_iff_hessian_quadratic_form_bounded :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    ContDiff ℝ 2 f →
      (f ∈ 𝓕[L, p]¹¹ ↔ ∀ x h : E,
        0 ≤ inner ℝ (hessian f x h) h ∧ inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2))

#check (@_root_.ConvexC1SeminormSmooth.hessian_quadratic_form_upper_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    f ∈ 𝓕[L, p]¹¹ → ContDiff ℝ 2 f → ∀ x h : E,
      inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2)

#check (@_root_.ConvexC1SeminormSmooth.of_convexOn_hessian_quadratic_form_upper_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal} {f : E → ℝ},
    ContDiff ℝ 2 f → ConvexOn ℝ Set.univ f →
      (∀ x h : E, inner ℝ (hessian f x h) h ≤ (L : ℝ) * (p h) ^ 2) → f ∈ 𝓕[L, p]¹¹)
