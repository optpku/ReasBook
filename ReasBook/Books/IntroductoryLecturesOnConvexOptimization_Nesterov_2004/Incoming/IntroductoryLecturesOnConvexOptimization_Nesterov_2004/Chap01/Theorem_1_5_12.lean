/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.Matrix.Order
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_19

import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

open scoped Gradient MatrixOrder

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Theorem 1.5.12 is source-facing at the Euclidean matrix view of Hessian-Lipschitz control.

Sampled owner-style declarations:
* `HasLipschitzContinuousHessian M f`, written on the theorem surface as `f ∈ C22[M]`, via
  Definition 1.5.3;
* `hessian f x`, the intrinsic Hessian owner from Definition 1.4.16;
* `Nesterov.hessianMatrix` from Definition 1.4.16;
* `fderiv_gradient_isSymmetric_of_contDiffAt` and `hessianMatrix_isSymm_of_contDiffAt` from
  Theorem 1.4.19;
* `ContinuousLinearMap.isPositive_iff` and `Matrix.isPositive_toEuclideanLin_iff`.

Owner abstraction:
* the Hessian operator `fderiv ℝ (∇ f) x`, with `Nesterov.hessianMatrix f x` as its Euclidean matrix view.

Primitive data:
* `f`
* `M`
* `x`
* `y`

Derived API:
* the operator-norm estimate `HasLipschitzContinuousHessian.norm_sub_le hf y x`
* the intrinsic Loewner bounds `HasLipschitzContinuousHessian.loewner_bounds`;
* the Euclidean matrix Loewner bounds `HasLipschitzContinuousHessian.matrix_loewner_bounds`
  obtained from that intrinsic theorem through
  `hessianMatrix_toEuclideanLin`
-/

#check (_root_.HasLipschitzContinuousHessian.loewner_bounds :
  ∀ {M : NNReal} {f : E → ℝ}, f ∈ C22[M] → ∀ x y : E,
    let s : ℝ := (M : ℝ) * ‖y - x‖
    hessian f x - s • 1 ≤ hessian f y ∧
      hessian f y ≤ hessian f x + s • 1)

variable {n : ℕ}

-- Proof sketch: apply the intrinsic Hessian comparison theorem in the Hilbert-space owner
-- `hessian f x`, then transport the two operator inequalities through the Euclidean matrix bridge
-- `hessianMatrix_toEuclideanLin`.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_5_12.lean
Theorem 1.5.12: if `f : ℝⁿ → ℝ` has `M`-Lipschitz Hessian, then `∇² f x` and `∇² f y`
differ by at most `M ‖y - x‖ I` in the Loewner order. -/
#check (_root_.HasLipschitzContinuousHessian.matrix_loewner_bounds :
  ∀ {M : NNReal} {f : EuclideanSpace ℝ (Fin n) → ℝ}, f ∈ C22[M] →
    ∀ x y : EuclideanSpace ℝ (Fin n),
    let s : ℝ := (M : ℝ) * ‖y - x‖
    ∇² f x - s • 1 ≤ ∇² f y ∧
      ∇² f y ≤ ∇² f x + s • 1)

end
