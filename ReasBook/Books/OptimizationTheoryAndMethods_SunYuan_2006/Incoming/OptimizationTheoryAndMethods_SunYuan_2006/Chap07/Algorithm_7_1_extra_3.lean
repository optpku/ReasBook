/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import ReasLib.Optimization.LeastSquares.Newton

open Matrix

-- Semantic recall: the source-facing Newton update belongs on top of the Chapter 7 least-squares
-- owners from `Theorem_7_2_2`, rather than duplicating their calculus definitions locally.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Algorithm_7_1_extra_3.lean
Chapter07 Algorithm 7.1-extra-3: for the nonlinear least-squares problem `(7.1.1)` with
residual map `r`, the Newton update at `x` is `x - G(x)⁻¹ g(x)`, where
`g(x) = leastSquaresGradient r x = J(x)ᵀ r(x)` and
`G(x) = leastSquaresHessianMatrix r x = J(x)ᵀ * J(x) + S(x)` with
`S(x) = leastSquaresCorrectionMatrix r x`. -/
#check (_root_.LeastSquares.newtonStep :
    ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (x : EuclideanSpace ℝ (Fin n)) [Invertible (leastSquaresHessianMatrix r x)],
      EuclideanSpace ℝ (Fin n))

#check (_root_.LeastSquares.newtonStep_eq :
    ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (x : EuclideanSpace ℝ (Fin n)) [Invertible (leastSquaresHessianMatrix r x)],
      _root_.LeastSquares.newtonStep r x =
        x - Matrix.toEuclideanLin (⅟ (leastSquaresHessianMatrix r x)) (leastSquaresGradient r x))

#check (_root_.LeastSquares.newtonStep_eq_transposeJacobian :
    ∀ {m n : ℕ} (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
      (x : EuclideanSpace ℝ (Fin n)) [Invertible (leastSquaresHessianMatrix r x)],
      _root_.LeastSquares.newtonStep r x =
        x -
          Matrix.toEuclideanLin
            (⅟ (leastSquaresHessianMatrix r x))
            (Matrix.toEuclideanLin
              ((residualJacobianMatrix r x)ᵀ)
              (r x)))
