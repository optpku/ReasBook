/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion

open ReasLib.Analysis.Convex

/- The reciprocal epigraph `Q = reciprocalEpigraph` is convex. -/
#check (_root_.ReasLib.Analysis.Convex.convex_reciprocalEpigraph : Convex ℝ reciprocalEpigraph)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_17.lean
Proposition 2.17: the convex hull of `{(0, 0)} ∪ Q` equals the canonical cone hull of `Q`,
where `Q = reciprocalEpigraph`. -/
#check (_root_.ReasLib.Analysis.Convex.convexHull_insert_zero_reciprocalEpigraph :
  convexHull ℝ (insert (0 : ℝ × ℝ) reciprocalEpigraph) =
    (PointedCone.hull ℝ reciprocalEpigraph : Set (ℝ × ℝ)))
