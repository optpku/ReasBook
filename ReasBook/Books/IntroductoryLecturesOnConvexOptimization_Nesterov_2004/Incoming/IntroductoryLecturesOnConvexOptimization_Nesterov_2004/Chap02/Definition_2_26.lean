/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_26.lean
Definition 2.26: The set `Q` is the epigraph of the reciprocal function on the positive ray.
The displayed condition `0 ≤ x₂` follows from `0 < x₁` and `1 / x₁ ≤ x₂`. -/
#check (_root_.ReasLib.Analysis.Convex.reciprocalEpigraph : Set (ℝ × ℝ))

#check (_root_.ReasLib.Analysis.Convex.mem_reciprocalEpigraph_iff :
  ∀ x : ℝ × ℝ, x ∈ _root_.ReasLib.Analysis.Convex.reciprocalEpigraph ↔
    0 < x.1 ∧ x.2 ≥ 1 / x.1)
