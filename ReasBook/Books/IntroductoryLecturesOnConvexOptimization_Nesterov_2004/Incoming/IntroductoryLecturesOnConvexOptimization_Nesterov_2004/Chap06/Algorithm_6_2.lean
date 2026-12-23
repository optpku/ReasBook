/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_27
import ReasLib.Analysis.Convex.LogSumExp

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Algorithm_6_2.lean
Algorithm 6.2: given a positive smoothing parameter `μ` and a score vector `u ∈ ℝ^m`, let
`\bar u = coordinateMaximum u` and let `centeredByCoordinateMaximum u` be the vector obtained by
subtracting `\bar u` from every coordinate of `u`. Then the log-sum-exp potential is recovered by
the numerically stable shift formula
`η μ u = \bar u + η μ (centeredByCoordinateMaximum u)`. -/
#check (_root_.eta_eq_coordinateMaximum_add_eta_centered :
  ∀ {m : ℕ} [NeZero m] (μ : {μ : ℝ // 0 < μ}) (u : EuclideanSpace ℝ (Fin m)),
    η μ u = coordinateMaximum u + η μ (centeredByCoordinateMaximum u))
