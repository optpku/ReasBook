/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/ReciprocalEpigraphOnPositiveRay.lean
The textbook set `Q` is the epigraph of `x ↦ 1 / x` on the positive ray.
The set `ℝ_+^{1,2}` is the nonnegative part of the first coordinate axis,
`Set.Ici 0 ×ˢ {0}`. The coordinates `x^(1), x^(2)` are represented by `x.1, x.2`. -/
#check (_root_.ReasLib.Analysis.Convex.reciprocalEpigraph : Set (ℝ × ℝ))

#check (_root_.ReasLib.Analysis.Convex.mem_reciprocalEpigraph_iff :
  ∀ x : ℝ × ℝ, x ∈ _root_.ReasLib.Analysis.Convex.reciprocalEpigraph ↔
    0 < x.1 ∧ x.2 ≥ 1 / x.1)

#check (_root_.ReasLib.Analysis.Convex.nonnegativeHorizontalRay : Set (ℝ × ℝ))

#check (_root_.ReasLib.Analysis.Convex.mem_nonnegativeHorizontalRay_iff :
  ∀ x : ℝ × ℝ, x ∈ _root_.ReasLib.Analysis.Convex.nonnegativeHorizontalRay ↔
    0 ≤ x.1 ∧ x.2 = 0)
