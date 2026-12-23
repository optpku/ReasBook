/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.HyperbolicRegion

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_18.lean
Proposition 2.18 identifies the second-coordinate image of the textbook region
`Q = {(τ, x) | 0 < τ ∧ x ≥ 1 / τ}` with the positive real half-line. The set
`reciprocalEpigraph` represents `Q`, and `mem_reciprocalEpigraph_iff` gives its defining inequalities.

If `(τ, x)` belongs to `Q`, then `x ≥ 1 / τ > 0`. Conversely, for `x > 0`, the point
`(1 / x, x)` belongs to `Q` and projects to `x`. -/
#check (_root_.ReasLib.Analysis.Convex.snd_image_reciprocalEpigraph :
  Prod.snd '' _root_.ReasLib.Analysis.Convex.reciprocalEpigraph = Set.Ioi (0 : ℝ))
