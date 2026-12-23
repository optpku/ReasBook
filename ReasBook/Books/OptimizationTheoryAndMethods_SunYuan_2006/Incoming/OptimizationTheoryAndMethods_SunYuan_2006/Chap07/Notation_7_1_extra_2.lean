/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Analysis.Calculus.LeastSquares.Derivatives
import ReasLib.Optimization.LeastSquares.QuadraticModel
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2

open Matrix
open scoped BigOperators LeastSquares

/- At a differentiability point of the residual, the objective gradient is `J(x)ᵀ r(x)`. -/
#check (_root_.gradient_nonlinearLeastSquaresObjective :
  ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ r x →
    gradient (nonlinearLeastSquaresObjective r) x = g[r](x))

/- At a differentiability point, `g(x) = ∑ i, r_i(x) • ∇ r_i(x)`. -/
#check (_root_.leastSquaresGradient_eq_sum :
  ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), DifferentiableAt ℝ r x →
    g[r](x) = ∑ i : Fin m, EuclideanSpace.equiv (Fin m) ℝ (r x) i •
      gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ EuclideanSpace.equiv (Fin m) ℝ (r y) i) x)

/- At a `C²` point of the residual, the objective Hessian is `G(x) = J(x)ᵀ J(x) + S(x)`. -/
#check (_root_.hessian_nonlinearLeastSquaresObjective :
  ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), ContDiffAt ℝ 2 r x →
    ConvexAnalysis.hessian (nonlinearLeastSquaresObjective r) x = G[r](x))

/- At a `C²` point, `G(x)` sums the Jacobian-row outer products and the residual-weighted
coordinate Hessians. -/
#check (_root_.leastSquaresHessianMatrix_eq_sum :
  ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)), ContDiffAt ℝ 2 r x →
    G[r](x) = ∑ i : Fin m,
      (Matrix.vecMulVec (fun j : Fin n ↦ J[r](x) i j) (fun j : Fin n ↦ J[r](x) i j) +
        EuclideanSpace.equiv (Fin m) ℝ (r x) i • residualCoordinateHessianMatrix r i x))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Notation_7_1_extra_2.lean
At a `C²` base point `xk` of the residual, the quadratic model in the displacement `x - xk`
uses the gradient `J(xk)ᵀ r(xk)` and the Hessian matrix `J(xk)ᵀ J(xk) + S(xk)`. -/
#check (_root_.Newton.matrixQuadraticModel_nonlinearLeastSquaresObjective :
  ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (xk x : EuclideanSpace ℝ (Fin n)), ContDiffAt ℝ 2 r xk →
    Newton.matrixQuadraticModel (nonlinearLeastSquaresObjective r) xk
        (ConvexAnalysis.hessian (nonlinearLeastSquaresObjective r)) (x - xk) =
      (1 / 2 : ℝ) *
          dotProduct (EuclideanSpace.equiv (Fin m) ℝ (r xk)) (EuclideanSpace.equiv (Fin m) ℝ (r xk)) +
        inner ℝ (((J[r](xk))ᵀ).toEuclideanLin (r xk)) (x - xk) +
        (1 / 2 : ℝ) * inner ℝ (x - xk)
          (((J[r](xk))ᵀ * J[r](xk) + S[r](xk)).toEuclideanLin (x - xk)))
