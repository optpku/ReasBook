/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_6
import ReasLib.Analysis.Matrix.EuclideanSeminorm

section

variable {n : ℕ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_23.lean
A positive-definite matrix induces the primal norm from the Euclidean bilinear form
`(x, y) ↦ ⟪Gx, y⟫`. Its dual is the support function of the closed primal unit ball. -/
#check (_root_.positiveDefMatrixNorm :
  (G : Matrix (Fin n) (Fin n) ℝ) → G.PosDef → Seminorm ℝ (EuclideanSpace ℝ (Fin n)))

#check (_root_.positiveDefMatrixNorm_isNorm :
  ∀ (G : Matrix (Fin n) (Fin n) ℝ) (hG : G.PosDef), (positiveDefMatrixNorm G hG).IsNorm)

#check (_root_.positiveDefMatrixNorm_def :
  ∀ (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (x : EuclideanSpace ℝ (Fin n)),
    positiveDefMatrixNorm G.1 G.2 x = Real.sqrt (inner ℝ (G.1.toEuclideanLin x) x))

#check (_root_.positiveDefMatrixNorm_dualNorm_apply :
  ∀ (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)),
    Seminorm.dualNorm (positiveDefMatrixNorm G.1 G.2) s =
      sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ s x) ''
        {x | positiveDefMatrixNorm G.1 G.2 x ≤ 1}))

#check (_root_.positiveDefMatrixNorm_dualNorm_eq_sqrt_inner_inv :
  ∀ (G : {G : Matrix (Fin n) (Fin n) ℝ // G.PosDef}) (s : EuclideanSpace ℝ (Fin n)),
    Seminorm.dualNorm (positiveDefMatrixNorm G.1 G.2) s =
      Real.sqrt (inner ℝ s (G.1⁻¹.toEuclideanLin s)))

end
