/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopFunction

universe u

open scoped WithTopConvexAnalysis

section

variable {X : Type u} [TopologicalSpace X] (f : X → WithTop ℝ) (x : X)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_3_0_2.lean
Definition 5.3.0.2 uses `Dom f` for the topological closure of the effective domain
`dom f = {x | f x < ⊤}` of an `ℝ ∪ {+∞}`-valued function.
The original `mem_Dom_iff` identifies membership in `Dom f` with membership in this closure. -/
#check (_root_.Iff.rfl : x ∈ Dom f ↔ x ∈ closure (dom f))

/- The original `dom_subset_Dom` states that the effective domain is contained
in its closed effective domain. -/
#check (_root_.subset_closure (s := dom f) : dom f ⊆ Dom f)

end
