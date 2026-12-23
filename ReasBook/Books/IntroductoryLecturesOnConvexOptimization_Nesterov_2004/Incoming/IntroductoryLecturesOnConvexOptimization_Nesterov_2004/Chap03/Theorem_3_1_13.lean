/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_12
import ReasLib.Analysis.Convex.Separation

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_13.lean
Theorem 3.1.13. Two disjoint closed convex sets admit a strongly separating oriented affine
hyperplane when one side is both nonempty and bounded. The ambient space is a nontrivial proper
real inner-product space, with positive-dimensional Euclidean spaces giving the textbook
`ℝⁿ` specialization.
-/
#check (@_root_.AreStronglySeparable.of_disjoint_of_bounded_one_side :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [ProperSpace E] [Nontrivial E]
    (Q₁ Q₂ : Set E),
    IsClosed Q₁ → IsClosed Q₂ → Convex ℝ Q₁ → Convex ℝ Q₂ → Disjoint Q₁ Q₂ →
    ((Q₁.Nonempty ∧ Bornology.IsBounded Q₁) ∨ (Q₂.Nonempty ∧ Bornology.IsBounded Q₂)) →
      AreStronglySeparable Q₁ Q₂)
