/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_19
import ReasLib.Analysis.Convex.Hessian.Operator

open InnerProductSpace

universe u

export Hessian (convexOn_iff_hessian_isPositive)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_4.lean
The textbook Euclidean-space criterion is the finite-dimensional specialization of
the real Hilbert-space equivalence. -/
#check (_root_.Hessian.convexOn_iff_hessian_isPositive :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    IsOpen Q → Convex ℝ Q → ContDiffOn ℝ 2 f Q →
      (ConvexOn ℝ Q f ↔ ∀ x ∈ Q, (hessian f x).IsPositive))

#check (_root_.convexOn_iff_hessian_quadratic_form_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ},
    IsOpen Q → Convex ℝ Q → ContDiffOn ℝ 2 f Q →
      (ConvexOn ℝ Q f ↔ ∀ x ∈ Q, ∀ s : E, 0 ≤ inner ℝ (hessian f x s) s))
