/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

open InnerProductSpace
open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Under a `C²` hypothesis, the intrinsic Hessian operator `hessian f x` is symmetric. -/
theorem fderiv_gradient_isSymmetric_of_contDiffAt {f : E → ℝ} {x : E}
    (hf : ContDiffAt ℝ 2 f x) :
    (hessian f x).IsSymmetric := by
  exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (hessian_isSelfAdjoint hf)

/-- Theorem 1.4.19: if `f : ℝⁿ → ℝ` is twice continuously differentiable at `x`, then the Hessian
matrix of `f` at `x` is symmetric. -/
theorem hessianMatrix_isSymm_of_contDiffAt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) :
    (∇² f x).IsSymm := by
  exact ConvexAnalysis.hessian_isSymm hf

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_4_19.lean
Theorem 1.4.19 states symmetry in the standard orthonormal basis of Euclidean space.
The intrinsic Hessian is the derivative of the gradient on a real Hilbert space;
its pairing with two directions evaluates the curried second Fréchet derivative. -/
#check (_root_.ConvexAnalysis.hessian_isSymm :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)},
    ContDiffAt ℝ 2 f x → (∇² f x).IsSymm)

end
