/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

noncomputable section

variable {n : ℕ}

/-- The Hessian matrix of a real function in the standard orthonormal basis of Euclidean space. -/
abbrev Nesterov.hessianMatrix (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrixOrthonormal (EuclideanSpace.basisFun (Fin n) ℝ) (hessian f x)

@[inherit_doc Nesterov.hessianMatrix]
scoped[Gradient] notation "∇²" => Nesterov.hessianMatrix

example (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Nesterov.hessianMatrix f x = ConvexAnalysis.hessian f x := by
  unfold Nesterov.hessianMatrix
  rw [hessian_def]
  rfl

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_4_16.lean
Definition 1.4.16 identifies the Hessian with the standard-basis matrix of the derivative
of the gradient. -/
#check (ConvexAnalysis.hessian : {n : ℕ} → (EuclideanSpace ℝ (Fin n) → ℝ) →
  EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)

end
