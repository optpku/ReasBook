/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Matrix

universe u

open scoped Gradient

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_17.lean
Definition 1.4.17 gives the second-order Taylor model on a real Hilbert space.
The model is determined by the function and base point and evaluated at a trial point.
Its Euclidean realization uses the Hessian matrix in the standard orthonormal basis.
The first-order model and quadratic regularization are available from the first-order model import.
-/
#check (_root_.secondOrderTaylorModelAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → ℝ)

#check (_root_.secondOrderTaylorModelAt_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E),
    secondOrderTaylorModelAt f x y =
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / 2 : ℝ) * inner ℝ (hessian f x (y - x)) (y - x))

#check (_root_.secondOrderTaylorModelAt_apply_hessianMatrix :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x y : EuclideanSpace ℝ (Fin n)),
    secondOrderTaylorModelAt f x y =
      f x + inner ℝ (∇ f x) (y - x) +
        (1 / 2 : ℝ) * inner ℝ ((∇² f x).toEuclideanLin (y - x)) (y - x))
