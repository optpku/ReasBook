/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion

open ReasLib.Analysis.Convex (reciprocalEpigraph)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_28.lean
Definition 2.28 identifies the pointed conic hull `𝒦(Q)` of
`Q = reciprocalEpigraph`, the epigraph of the reciprocal function on the positive real ray,
with the open positive quadrant `Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)` together with the origin. -/
#check (_root_.ReasLib.Analysis.Convex.conicHull_reciprocalEpigraph_eq_quadrant_or_origin :
  (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)) =
    (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∪ ({0} : Set (ℝ × ℝ)))

/- Membership in `𝒦(Q)` means either being the origin or having both coordinates strictly
positive. -/
#check (_root_.ReasLib.Analysis.Convex.mem_conicHull_reciprocalEpigraph_iff :
  ∀ x : ℝ × ℝ, x ∈ (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)) ↔
    x = 0 ∨ 0 < x.1 ∧ 0 < x.2)
