/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_3_1
import ReasLib.Optimization.Algorithms.LevelMethod.History

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_35.lean
Lemma 3.35. If the gap at index `p` satisfies `δ_p ≥ (1 - α) * δ_k`, then the gap drop
`δ_k - δ_p` is bounded above by `α * δ_k`. Rearranging the claimed bound gives the hypothesis.
-/
#check (_root_.LevelMethodHistory.gap_drop_le :
  ∀ (history : LevelMethodHistory) {k p : ℕ} {α : ℝ},
    (1 - α) * history.gap k ≤ history.gap p →
    history.gap k - history.gap p ≤ α * history.gap k)
