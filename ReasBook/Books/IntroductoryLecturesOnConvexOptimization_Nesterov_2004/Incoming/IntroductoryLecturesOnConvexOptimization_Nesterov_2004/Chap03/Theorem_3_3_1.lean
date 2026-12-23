/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_71
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_3_1
import ReasLib.Optimization.Algorithms.LevelMethod.IterationBound

open scoped LevelMethodNotation

/- Theorem 3.3.1 lies in the chapter's level-method scalar-history domain.

Sampled owner declarations:
* `LevelMethodHistory` in `Lemma_3_3_1`, the owner bundle for `(\hat f_k^*, f_k^*)`
* `LevelMethodHistory.gap` in `Lemma_3_3_1`, the canonical gap `δ_k`
* `LevelMethodHistory.shouldStop` in `Lemma_3_3_1`, the canonical stopping predicate `δ_k ≤ ε`
* `LevelMethodHistory.optimalValue_sub_fStar_le_epsilon_of_shouldStop` in `Lemma_3_3_1`, the
  owner consequence of the stopping test

Best owner abstraction:
* `LevelMethodHistory`

Primitive data:
* `history.approximateOptimalValue`
* `history.optimalValue`

Derived API:
* `history.gap`
* `history.shouldStop`

The iteration cap and stopping theorems use this scalar-history API for the gap and stopping rule.
-/

#check (_root_.levelMethodIterationCap : ℝ → ℝ → ℝ → ℝ → ℕ)

#check (_root_.exists_stopping_index_le_levelMethodIterationCap :
  ∀ (history : LevelMethodHistory) {M_f D ε α : ℝ}
    (_ : 0 < ε)
    (_ : α ∈ Set.Ioo (0 : ℝ) 1)
    (_ :
      ∀ {k p : ℕ}, k ≤ p →
        δ[history](p) ≥ (1 - α) * δ[history](k) →
        0 < δ[history](p) →
        ((p + 1 - k : ℕ) : ℝ) ≤
          (M_f ^ (2 : ℕ) * D ^ (2 : ℕ)) /
            ((1 - α) ^ (2 : ℕ) * δ[history](p) ^ (2 : ℕ))),
    ∃ k ≤ levelMethodIterationCap M_f D ε α,
      history.shouldStop ε k)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_3_1.lean
Theorem 3.3.1 combines the iteration cap from the interval bound of Lemma 3.3.3
with the accuracy guarantee at every stopping index. -/
#check (_root_.LevelMethodHistory.exists_stop_le_iterationCap_and_sub_optimum_le :
  ∀ (history : LevelMethodHistory) {fStar M_f D ε α : ℝ}
    (_ : 0 < ε)
    (_ : α ∈ Set.Ioo (0 : ℝ) 1)
    (_ : ∀ k : ℕ, history.approximateOptimalValue k ≤ fStar)
    (_ :
      ∀ {k p : ℕ}, k ≤ p →
        δ[history](p) ≥ (1 - α) * δ[history](k) →
        0 < δ[history](p) →
        ((p + 1 - k : ℕ) : ℝ) ≤
          (M_f ^ (2 : ℕ) * D ^ (2 : ℕ)) /
            ((1 - α) ^ (2 : ℕ) * δ[history](p) ^ (2 : ℕ))),
    (∃ k ≤ levelMethodIterationCap M_f D ε α,
      history.shouldStop ε k) ∧
      ∀ k : ℕ,
        history.shouldStop ε k →
          history.optimalValue k - fStar ≤ ε)
