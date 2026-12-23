/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Remark_3_1_2_3
import ReasLib.Analysis.Convex.LogSumExpEpigraph

open scoped BigOperators

universe v

#check (_root_.logSumExp : ∀ {ι : Type v} [Fintype ι], EuclideanSpace ℝ ι → ℝ)

#check (_root_.logSumExp_apply : ∀ {ι : Type v} [Fintype ι] (x : EuclideanSpace ℝ ι),
  logSumExp x = Real.log (∑ i : ι, Real.exp (x i)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_7_11.lean
Definition 5.4.7.11 gives the conic-hull epigraph of log-sum-exp in the coordinates
`(x, t, τ)`. The condition `τ > 0` allows the scaled-input inequality `t ≥ τ f(x / τ)`,
and the coordinate map `(x, t, τ) ↦ ((τ, x), t)` identifies this set with the constrained
epigraph of the perspective transform on positive scales. Taking `ι = Fin n` recovers
the textbook cone. -/
#check (_root_.logSumExpEpigraphCone :
  ∀ {ι : Type v} [Fintype ι], Set (EuclideanSpace ℝ ι × ℝ × ℝ))

#check (_root_.mem_logSumExpEpigraphCone_iff :
  ∀ {ι : Type v} [Fintype ι] (x : EuclideanSpace ℝ ι) (t τ : ℝ),
    (x, t, τ) ∈ logSumExpEpigraphCone ↔ 0 < τ ∧ τ * logSumExp (τ⁻¹ • x) ≤ t)
