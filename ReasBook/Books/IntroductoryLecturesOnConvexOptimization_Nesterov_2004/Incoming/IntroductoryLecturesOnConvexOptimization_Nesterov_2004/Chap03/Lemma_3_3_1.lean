/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.LevelMethod.History

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_3_1.lean: Lemma 3.3.1. -/
#check (_root_.LevelMethodHistory.levelValue_ge_approximateOptimalValue_of_gap_large_enough :
  ∀ (history : LevelMethodHistory) {α : ℝ} {k p : ℕ},
    α ≤ 1 →
    (∀ j : ℕ, history.optimalValue (j + 1) ≤ history.optimalValue j) →
    (∀ j : ℕ, history.gap (j + 1) ≤ history.gap j) →
    (1 - α) * history.gap k ≤ history.gap p →
    ∀ {i : ℕ}, k ≤ i → i ≤ p → history.approximateOptimalValue p ≤ history.levelValue α i)
