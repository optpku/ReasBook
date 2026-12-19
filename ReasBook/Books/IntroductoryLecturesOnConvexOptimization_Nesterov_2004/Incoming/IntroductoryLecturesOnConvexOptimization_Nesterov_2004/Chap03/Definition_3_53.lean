/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Data.Nat.FeasibleSubsequence

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_53.lean:
Definition 3.53. The counter `i(k)` is the prefix count `Nat.count` specialized to
`fun j ↦ y j ∈ Q` with classical decidability. It counts feasible indices strictly before
`k`, so `i(0) = 0`. -/
#check (_root_.Nat.count : ∀ (p : ℕ → Prop) [DecidablePred p], ℕ → ℕ)

/- The selected sequence samples `y` at the canonical feasible indices:
`feasibleSubsequence Q y i = y (Nat.nth (fun j ↦ y j ∈ Q) i)`. -/
#check (_root_.feasibleSubsequence : {α : Type u} → Set α → (ℕ → α) → ℕ → α)

/- At the counted position of a feasible index `k`, selection recovers `y k`. -/
#check (_root_.feasibleSubsequence_count_eq_self_of_feasible :
  {α : Type u} → (Q : Set α) → (y : ℕ → α) → {k : ℕ} → y k ∈ Q →
    feasibleSubsequence Q y (@Nat.count (fun j ↦ y j ∈ Q) (Classical.decPred _) k) = y k)
