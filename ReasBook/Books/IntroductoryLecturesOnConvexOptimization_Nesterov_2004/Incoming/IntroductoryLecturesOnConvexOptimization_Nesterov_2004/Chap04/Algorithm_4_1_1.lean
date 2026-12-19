/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Optimization.Algorithms.RegularizedNewton.Step

open scoped Gradient

universe u

/- Algorithm 4.1.1 lies in the second-order / Levenberg--Marquardt regularization domain.

Sampled owner-style declarations:
* `hessian` in `Chap01/Definition_1_4_16`, the intrinsic Hessian operator owner;
* `Nesterov.hessianMatrix` / `∇²`, the Euclidean matrix bridge for that owner;
* `ContinuousLinearMap.det`, the intrinsic finite-dimensional nondegeneracy owner;
* `ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero`, the canonical inverse bridge for a
  nondegenerate operator;
* `Matrix.PosDef`, the Euclidean bridge owner for strict positivity.

Source/core/bridge triage:
* source-facing: the regularized Hessian `G_k` and the Levenberg--Marquardt update at `x_k`;
* core/canonical: the intrinsic operator `hessian f xk + γ • 1`;
* bridge/view: the textbook Euclidean matrix formula `G_k = ∇² f xk + γ I` together with the
  positive-definiteness witness on that matrix view.

Primitive data:
* the objective `f`;
* the current iterate `xk`;
* the regularization parameter `γ`.

Derived API:
* the intrinsic regularized Hessian operator;
* the intrinsic nondegeneracy hypothesis needed to invert that operator in finite dimensions;
* in Euclidean coordinates, the matrix identity
  `G_k = ∇² f(x_k) + γ I`;
* the Euclidean bridge from matrix positive definiteness to operator nondegeneracy;
* the regularized Newton step, defined through the intrinsic inverse operator and restated below
  in the textbook inverse-matrix form.

This refinement keeps the public owner on the intrinsic Hessian operator and treats the raw matrix
formula only as a Euclidean bridge. -/

#check (_root_.RegularizedNewton.shiftedHessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → ℝ → (E →L[ℝ] E))

#check (_root_.RegularizedNewton.step :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (x : E) (γ : ℝ),
    (RegularizedNewton.shiftedHessian f x γ).det ≠ 0 → E)

#check (_root_.RegularizedNewton.shiftedHessian_eq_toEuclideanLin :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ),
    (RegularizedNewton.shiftedHessian f x γ :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (∇² f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin)

#check (_root_.RegularizedNewton.shiftedHessian_det_ne_zero_of_posDef :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ),
    (∇² f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef →
      (RegularizedNewton.shiftedHessian f x γ).det ≠ 0)

#check (_root_.RegularizedNewton.step_eq_matrixFormula :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hG : (RegularizedNewton.shiftedHessian f x γ).det ≠ 0),
    RegularizedNewton.step f x γ hG =
      x - ((∇² f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (∇ f x))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Algorithm_4_1_1.lean
The Levenberg–Marquardt update uses the inverse of the positive-definite regularized Hessian
matrix to compute the displacement from the current iterate. -/
#check (_root_.RegularizedNewton.step_eq_matrixFormula_of_posDef :
  ∀ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (hG : (∇² f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef),
    RegularizedNewton.step f x γ
        (RegularizedNewton.shiftedHessian_det_ne_zero_of_posDef f x γ hG) =
      x - ((∇² f x + γ • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹).toEuclideanLin (∇ f x))
