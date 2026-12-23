/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Remark_6_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_23
import ReasLib.Analysis.Matrix.EuclideanSeminorm

open scoped PositiveDefMatrixNorm

section

variable {m : ℕ}
variable (G : {G : Matrix (Fin m) (Fin m) ℝ // G.PosDef}) (x0 : EuclideanSpace ℝ (Fin m))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_46.lean
Definition 7.46 takes the quadratic prox function centered at `x₀` for the seminorm
induced by the positive-definite matrix `G`. Its value at `x` is half the squared
weighted norm of `x - x₀`. -/
#check (_root_.Seminorm.quadraticDistanceTo (positiveDefMatrixNorm G.1 G.2) x0 :
  EuclideanSpace ℝ (Fin m) → ℝ)

end

#check (_root_.positiveDefMatrixNorm_quadraticDistanceTo_apply :
  ∀ {m : ℕ} (G : {G : Matrix (Fin m) (Fin m) ℝ // G.PosDef})
    (x0 x : EuclideanSpace ℝ (Fin m)),
    (positiveDefMatrixNorm G.1 G.2).quadraticDistanceTo x0 x =
      (1 / 2 : ℝ) * ‖x - x0‖[G] ^ (2 : ℕ))
