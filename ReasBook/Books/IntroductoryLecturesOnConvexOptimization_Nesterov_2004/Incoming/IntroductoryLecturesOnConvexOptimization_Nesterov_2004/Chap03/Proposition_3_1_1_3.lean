/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import ReasLib.Analysis.Convex.ClosedWithTopFunction

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_1_1_3.lean
Nesterov, Proposition 3.1.1.3. The textbook's `ℝⁿ` result is stated here for any real module
equipped with a topology. A continuous real-valued function convex on the whole module has
a closed convex epigraph after pointwise coercion to `WithTop ℝ`.
-/
#check (_root_.closedConvexFunction_coe_of_convexOn_continuous :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X] {f : X → ℝ},
    ConvexOn ℝ Set.univ f → Continuous f →
      ClosedConvexFunction (fun x ↦ (f x : WithTop ℝ)))
