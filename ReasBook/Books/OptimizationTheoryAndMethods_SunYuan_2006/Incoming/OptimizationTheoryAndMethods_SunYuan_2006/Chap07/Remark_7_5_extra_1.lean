/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import ReasLib.Optimization.LeastSquares.Secant

open Matrix
open scoped BigOperators

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Remark_7_5_extra_1.lean
Chapter07 Remark 7.5-extra-1 (1): if `Bₖ₊₁ = ∑ i, r_i(xₖ₊₁) • (H_i)ₖ₊₁`, the residual map is
differentiable at `xₖ` and `xₖ₊₁`, and each component secant approximation satisfies
`(H_i)ₖ₊₁ (xₖ₊₁ - xₖ) = ∇r_i(xₖ₊₁) - ∇r_i(xₖ)`, then `Bₖ₊₁` satisfies the Hessian-form
quasi-Newton equation with secant vector `(J(xₖ₊₁) - J(xₖ))ᵀ r(xₖ₊₁)`. -/
#check (_root_.LeastSquares.correctionSecant_of_componentSecants :
    ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (xk xk1 : EuclideanSpace ℝ (Fin n))
      (Bnext : Matrix (Fin n) (Fin n) ℝ) (componentHessians : Fin m → Matrix (Fin n) (Fin n) ℝ)
      (hxk : DifferentiableAt ℝ r xk) (hxk1 : DifferentiableAt ℝ r xk1)
      (hB :
        Bnext = ∑ i : Fin m, EuclideanSpace.equiv (Fin m) ℝ (r xk1) i • componentHessians i)
      (hHi :
        ∀ i : Fin m,
          (componentHessians i).toEuclideanLin (xk1 - xk) =
            gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
              EuclideanSpace.equiv (Fin m) ℝ (r y) i) xk1 -
            gradient (fun y : EuclideanSpace ℝ (Fin n) ↦
              EuclideanSpace.equiv (Fin m) ℝ (r y) i) xk),
      satisfiesQuasiNewtonEquationHessianForm
        Bnext.toEuclideanLin
        (xk1 - xk)
        (((residualJacobianMatrix r xk1 - residualJacobianMatrix r xk)ᵀ).toEuclideanLin
          (r xk1)))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Remark_7_5_extra_1.lean
Chapter07 Remark 7.5-extra-1 (2): if
`(J(xₖ₊₁)ᵀ J(xₖ₊₁) + Bₖ₊₁) sₖ = ∇f(xₖ₊₁) - ∇f(xₖ)` for the Chapter 7 least-squares gradient
`∇f(x) = leastSquaresGradient r x`, then
`Bₖ₊₁ sₖ = ∇f(xₖ₊₁) - ∇f(xₖ) - J(xₖ₊₁)ᵀ J(xₖ₊₁) sₖ`. -/
#check (_root_.LeastSquares.correctionAction_eq_gradientDifference_sub_normalAction :
    ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (xk xk1 s : EuclideanSpace ℝ (Fin n)) (Bnext : Matrix (Fin n) (Fin n) ℝ)
      (hstep :
        (gaussNewtonNormalMatrix r xk1 + Bnext).toEuclideanLin s =
          leastSquaresGradient r xk1 - leastSquaresGradient r xk),
      Bnext.toEuclideanLin s =
        leastSquaresGradient r xk1 - leastSquaresGradient r xk -
          (gaussNewtonNormalMatrix r xk1).toEuclideanLin s)
