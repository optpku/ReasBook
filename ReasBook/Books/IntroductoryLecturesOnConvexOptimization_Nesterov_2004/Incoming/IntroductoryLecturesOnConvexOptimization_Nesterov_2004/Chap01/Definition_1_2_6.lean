/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convergence.GeometricRate

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_6.lean
Definition 1.2.6. A real sequence has a linear rate of convergence if some coefficient
`c > 0` and rate parameter `0 < q ≤ 1` give `r k ≤ c * (1 - q)^k` at every natural index.
-/
#check (_root_.hasLinearRateOfConvergence_iff :
  ∀ r : ℕ → ℝ, HasLinearRateOfConvergence r ↔
    ∃ c > 0, ∃ q : ℝ, 0 < q ∧ q ≤ 1 ∧ HasGeometricRateOfConvergence r q c)
