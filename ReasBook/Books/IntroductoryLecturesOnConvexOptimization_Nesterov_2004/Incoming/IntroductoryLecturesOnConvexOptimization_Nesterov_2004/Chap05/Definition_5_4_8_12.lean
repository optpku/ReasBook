/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_1_4
import ReasLib.Analysis.Convex.PowerEpigraphBarrier

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_8_12.lean
Definition 5.4.8.12 gives the textbook barrier `F₄` on `ℝ²` by
`F₄(x, t) = - log t - log (t^(2 / p) - x^2)`.
Theorem 5.4.8.5 compares it with the power-cone barrier on the slice
`((t, 1), x)` when `0 ≤ t`. -/
#check (_root_.separableLogBarrierF4 : ℝ → ℝ × ℝ → ℝ)

#check (_root_.separableLogBarrierF4_apply : ∀ p x t : ℝ,
  _root_.separableLogBarrierF4 p (x, t) =
    -Real.log t - Real.log (Real.rpow t (2 / p) - x ^ (2 : ℕ)))
