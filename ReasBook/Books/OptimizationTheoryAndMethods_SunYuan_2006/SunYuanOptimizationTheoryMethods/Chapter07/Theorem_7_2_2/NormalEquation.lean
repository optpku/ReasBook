/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2.DifferentialData
import ReasLib.Optimization.LeastSquares.NormalEquation
import Mathlib.Tactic.Recall

noncomputable section

open Matrix
open scoped LeastSquares
open scoped Matrix.Norms.L2Operator

section

variable {m n : ℕ}

#check @_root_.gaussNewtonNormalMatrix

recall _root_.gaussNewtonNormalMatrix_eq (r : Point n → Residual m) (x : Point n) :
    gaussNewtonNormalMatrix r x = (J[r](x))ᵀ * J[r](x)

#check @_root_.solvesGaussNewtonNormalEquation

recall _root_.solvesGaussNewtonNormalEquation_iff (r : Point n → Residual m) (xk xNext : Point n) :
    solvesGaussNewtonNormalEquation r xk xNext ↔
      (gaussNewtonNormalMatrix r xk).toEuclideanLin (xNext - xk) = -g[r](xk)

#check @_root_.gaussNewtonLinearErrorCoefficient

recall _root_.gaussNewtonLinearErrorCoefficient_eq (r : Point n → Residual m) (xStar : Point n) :
    gaussNewtonLinearErrorCoefficient r xStar =
      ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖S[r](xStar)‖

recall _root_.gaussNewtonLinearErrorCoefficient_eq_zero_of_residual_eq_zero (r : Point n → Residual m) (xStar : Point n) (hResidualZero : r xStar = 0) :
    gaussNewtonLinearErrorCoefficient r xStar = 0

end
