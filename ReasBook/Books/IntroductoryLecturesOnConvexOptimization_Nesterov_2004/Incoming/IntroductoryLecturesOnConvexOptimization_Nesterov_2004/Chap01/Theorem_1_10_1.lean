/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import ReasLib.Order.ConditionallyCompleteLattice.Minimax
universe u v w

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_10_1.lean
-/
#check (_root_.iSup_iInf_le_iInf_iSup_of_bdd :
    ∀ {Q₁ : Type u} {Q₂ : Type v} {α : Type w} [ConditionallyCompleteLattice α]
      [Nonempty Q₁] [Nonempty Q₂] (F : Q₁ → Q₂ → α),
      (∀ u, BddBelow (Set.range (fun x ↦ F x u))) →
      (∀ x, BddAbove (Set.range (F x))) →
      (⨆ u, ⨅ x, F x u) ≤ ⨅ x, ⨆ u, F x u)
