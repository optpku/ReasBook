/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Remark_6_1_1
import ReasLib.Analysis.Convex.SupportFunction.QuadraticSmoothing

open Matrix

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_15.lean
Definition 7.15 specializes the Chapter 6 regularized supremum to the matrix-to-dual
map `x ↦ (u ↦ ⟪Ax, u⟫)`, zero smooth terms, and the origin-centered Euclidean prox term
`d₂(u) = (1 / 2) ‖u‖² = quadraticDistanceTo 0 u`. The supremum is over the feasible
dual set `Q₂`. -/
#check (_root_.smoothedPrimalObjective_quadraticSupport_apply :
  ∀ {m n : ℕ} (Q₂ : Set (EuclideanSpace ℝ (Fin m))) (A : Matrix (Fin m) (Fin n) ℝ)
    (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
    smoothedPrimalObjective (supportFunctionSmoothingMap A) Q₂ 0 0
        (quadraticDistanceTo (0 : EuclideanSpace ℝ (Fin m))) μ x =
      sSup ((fun u : EuclideanSpace ℝ (Fin m) ↦
        inner ℝ (A.toEuclideanLin x) u - μ * ((1 / 2 : ℝ) * ‖u‖ ^ (2 : ℕ))) '' Q₂))

section

variable {m n : ℕ} (Q₂ : Set (EuclideanSpace ℝ (Fin m))) (A : Matrix (Fin m) (Fin n) ℝ)
  (μ : {t : ℝ // 0 < t}) (x : EuclideanSpace ℝ (Fin n))

set_option linter.hashCommand false in
#check (smoothedPrimalObjective (supportFunctionSmoothingMap A) Q₂ 0 0
  (quadraticDistanceTo (0 : EuclideanSpace ℝ (Fin m))) (μ : ℝ) x : ℝ)

end
