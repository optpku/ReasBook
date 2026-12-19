/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_7

open scoped EllipsoidNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_56.lean
Definition 3.56 gives the Euclidean ellipsoid E(H, x̄) with shape matrix H and center x̄.
It consists of the points whose displacement from x̄ has inverse quadratic form at most one. -/
#check (_root_.affineEllipsoid :
  ∀ {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (xBar : EuclideanSpace ℝ (Fin n)),
    Set (EuclideanSpace ℝ (Fin n)))

/- The membership equivalence expresses the defining quadratic inequality using
Matrix.toEuclideanLin for the linear action of the inverse shape matrix. -/
#check (_root_.mem_affineEllipsoid_iff :
  ∀ {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} {xBar x : EuclideanSpace ℝ (Fin n)},
    x ∈ E(H, xBar) ↔
      inner ℝ (Matrix.toEuclideanLin H⁻¹ (x - xBar)) (x - xBar) ≤ 1)
