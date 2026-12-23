/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.LeastSquares.PolynomialExample
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2

open LeastSquares.PolynomialExample

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Exercise_7_2.lean
(1) Compute the gradient of `f(x) = (1 / 2) * ‖r(x)‖^2` as the explicit vector
given by the nonlinear least-squares formula `J(x)ᵀ r(x)`.
-/
#check (_root_.LeastSquares.PolynomialExample.gradient_objective :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      gradient objective x = gradientVector x)

/- (2) Compute the Jacobian Gram product `J(x)ᵀ J(x)`.
-/
#check (_root_.LeastSquares.PolynomialExample.jacobian_transpose_mul :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      (jacobianMatrix x).transpose * jacobianMatrix x = normalMatrix x)

/- (3) Compute the Hessian of the objective as the Gauss–Newton matrix plus the
residual-weighted second-derivative correction, viewed as a Euclidean linear map.
-/
#check (_root_.LeastSquares.PolynomialExample.fderiv_gradient_objective :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (gradient objective) x = Matrix.toEuclideanLin (hessianMatrix x))

/- (4) At the origin, `J(x)ᵀ J(x)` and `∇² f(x)` differ. The printed point
`x = (0, 0)ᵀ` is interpreted as the origin of `ℝ³`, since the residuals
depend on three variables.
-/
#check (_root_.LeastSquares.PolynomialExample.jacobianGram_ne_hessianAtZero :
    Matrix.toEuclideanLin ((jacobianMatrix zeroPoint).transpose * jacobianMatrix zeroPoint) ≠
      fderiv ℝ (gradient objective) zeroPoint)

#check (_root_.LeastSquares.PolynomialExample.residual :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 5))

#check (_root_.LeastSquares.PolynomialExample.objective : EuclideanSpace ℝ (Fin 3) → ℝ)

#check (_root_.LeastSquares.PolynomialExample.jacobianMatrix :
    EuclideanSpace ℝ (Fin 3) → Matrix (Fin 5) (Fin 3) ℝ)

#check (_root_.LeastSquares.PolynomialExample.gradientVector :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))

#check (_root_.LeastSquares.PolynomialExample.normalMatrix :
    EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)

#check (_root_.LeastSquares.PolynomialExample.correctionMatrix :
    EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)

#check (_root_.LeastSquares.PolynomialExample.hessianMatrix :
    EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)

#check (_root_.LeastSquares.PolynomialExample.zeroPoint : EuclideanSpace ℝ (Fin 3))

#check (_root_.LeastSquares.PolynomialExample.objective_eq :
    objective = nonlinearLeastSquaresObjective residual)

#check (_root_.LeastSquares.PolynomialExample.jacobianMatrix_eq :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      jacobianMatrix x = residualJacobianMatrix residual x)

#check (_root_.LeastSquares.PolynomialExample.gradientVector_eq :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      gradientVector x = leastSquaresGradient residual x)

#check (_root_.LeastSquares.PolynomialExample.normalMatrix_eq :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      normalMatrix x = gaussNewtonNormalMatrix residual x)

#check (_root_.LeastSquares.PolynomialExample.correctionMatrix_eq :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      correctionMatrix x = leastSquaresCorrectionMatrix residual x)

#check (_root_.LeastSquares.PolynomialExample.hessianMatrix_eq :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      hessianMatrix x = leastSquaresHessianMatrix residual x)

#check (_root_.LeastSquares.PolynomialExample.gradientVector_eq_transpose_apply :
    ∀ x : EuclideanSpace ℝ (Fin 3),
      gradientVector x = Matrix.toEuclideanLin (jacobianMatrix x).transpose (residual x))
