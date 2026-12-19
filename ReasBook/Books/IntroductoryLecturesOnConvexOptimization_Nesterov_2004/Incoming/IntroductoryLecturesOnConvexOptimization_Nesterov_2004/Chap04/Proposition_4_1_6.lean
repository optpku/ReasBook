/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.TriangularTransformation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_1_6.lean
The triangular transformation fixes the first coordinate and adds a differentiable correction
depending on the strictly earlier coordinates to each higher coordinate. Its Jacobian has unit
diagonal and determinant one. The standard matrix has output coordinates as rows and input
coordinates as columns, so it is lower triangular. The source uses the transposed, upper
triangular convention, which gives the same determinant.
-/
#check (_root_.EuclideanSpace.TriangularTransformation.fderiv_det_eq_one :
  ∀ {n : ℕ} (u : EuclideanSpace.TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)), LinearMap.det (fderiv ℝ u.toFun x).toLinearMap = 1)

#check (_root_.EuclideanSpace.TriangularTransformation.differentiable :
  ∀ {n : ℕ} (u : EuclideanSpace.TriangularTransformation n), Differentiable ℝ u.toFun)

#check (_root_.EuclideanSpace.TriangularTransformation.fderivMatrix_apply_eq_zero_of_lt :
  ∀ {n : ℕ} (u : EuclideanSpace.TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) {i j : Fin n.succ},
    i < j → EuclideanSpace.fderivMatrix u.toFun x i j = 0)

#check (_root_.EuclideanSpace.TriangularTransformation.fderivMatrix_apply_self :
  ∀ {n : ℕ} (u : EuclideanSpace.TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)) (i : Fin n.succ),
    EuclideanSpace.fderivMatrix u.toFun x i i = 1)

#check (_root_.EuclideanSpace.TriangularTransformation.fderivMatrix_blockTriangular :
  ∀ {n : ℕ} (u : EuclideanSpace.TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)),
    (EuclideanSpace.fderivMatrix u.toFun x).BlockTriangular OrderDual.toDual)

#check (_root_.EuclideanSpace.TriangularTransformation.fderiv_det_ne_zero :
  ∀ {n : ℕ} (u : EuclideanSpace.TriangularTransformation n)
    (x : EuclideanSpace ℝ (Fin n.succ)), LinearMap.det (fderiv ℝ u.toFun x).toLinearMap ≠ 0)
