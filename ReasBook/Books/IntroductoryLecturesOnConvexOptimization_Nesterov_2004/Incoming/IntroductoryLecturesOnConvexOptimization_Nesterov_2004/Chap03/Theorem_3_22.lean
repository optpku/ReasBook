/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_4_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_1_18
import ReasLib.Analysis.Convex.Subdifferential.WithTopSupport

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_22.lean
Theorem 3.22. Every subgradient at x₀ supports the sublevel set at x₀ in the
forward-displacement convention ⟪g, x - x₀⟫ ≤ 0. This is equivalent to the
earlier bound 0 ≤ ⟪g, x₀ - x⟫. Taking E = EuclideanSpace ℝ (Fin n) recovers
the textbook statement on ℝⁿ. -/
#check (_root_.WithTopConvexAnalysis.inner_sub_nonpos_of_mem_subdifferential :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x0 g : E} (hg : g ∈ ∂ f(x0)) {x : E} (hx : f x ≤ f x0),
    inner ℝ g (x - x0) ≤ 0)

/- If the subgradient is nonzero, rewriting the displacement bound gives closed
lower half-space containment. The base point x₀ lies in the sublevel set and on
the hyperplane with normal g and offset ⟪g, x₀⟫. -/
#check (_root_.WithTopConvexAnalysis.isSupporting_sublevelSet :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x0 g : E} (hg : g ∈ ∂ f(x0)) (hg0 : g ≠ 0),
    (AffineHyperplane.mk g hg0 (inner ℝ g x0)).IsSupporting {x : E | f x ≤ f x0})

/- The same supporting hyperplane expressed in its normal and offset coordinates. -/
#check (_root_.WithTopConvexAnalysis.isSupportingHyperplane_sublevelSet :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {x0 g : E} (hg : g ∈ ∂ f(x0)) (hg0 : g ≠ 0),
    IsSupportingHyperplane {x : E | f x ≤ f x0} g (inner ℝ g x0))
