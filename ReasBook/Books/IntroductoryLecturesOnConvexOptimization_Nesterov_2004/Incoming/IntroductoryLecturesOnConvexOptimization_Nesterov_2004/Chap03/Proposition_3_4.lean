/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_1_1_3

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_4.lean
Nesterov, Proposition 3.4. A continuous real-valued function convex on all of Euclidean
space is a closed convex function after pointwise coercion to `WithTop ℝ`.
The theorem in `ReasLib.Analysis.Convex.ClosedWithTopFunction` holds for any real module
`X` equipped with a topology. The coerced function is finite everywhere, so its effective
domain is all of `X`. Its real-height epigraph is closed by continuity
(`IsClosed.epigraph`) and convex by `ConvexOn.convex_epigraph`.
-/
#check (_root_.closedConvexFunction_coe_of_convexOn_continuous :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {f : X → ℝ},
    ConvexOn ℝ Set.univ f → Continuous f →
      ClosedConvexFunction (fun x ↦ (f x : WithTop ℝ)))
