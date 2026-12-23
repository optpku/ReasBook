/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import ReasLib.Analysis.Convex.OneSidedRounding

open scoped PositiveDefMatrixNorm

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_31.lean
Definition 7.31 gives the one-sided updated matrix `G(α)` with dual radius `r = ‖g‖[G,*]`.
The textbook interval restriction and nonvanishing hypotheses apply to later estimates.
-/
#check (_root_.oneSidedRoundingUpdatedMatrix :
  ∀ {n : ℕ}, (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) →
    (g : EuclideanSpace ℝ (Fin n)) → (α : ℝ) → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.oneSidedRoundingUpdatedMatrix_def :
  ∀ {n : ℕ} (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef})
    (g : EuclideanSpace ℝ (Fin n)) (α : ℝ),
    _root_.oneSidedRoundingUpdatedMatrix G g α =
      (1 - α) • G.1 +
        ((α / ‖g‖[G,*]) +
            (((‖g‖[G,*] - 1) / 2) ^ (2 : ℕ)) * (α / ‖g‖[G,*]) ^ (2 : ℕ)) •
          Matrix.vecMulVec g g)
