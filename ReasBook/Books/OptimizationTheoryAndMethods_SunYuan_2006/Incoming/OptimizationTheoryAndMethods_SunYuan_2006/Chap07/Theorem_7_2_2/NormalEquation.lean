/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2.DifferentialData
import ReasLib.Optimization.LeastSquares.NormalEquation

open Matrix
open scoped LeastSquares Matrix.Norms.L2Operator

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_2_2/NormalEquation.lean
The Gauss–Newton normal matrix, the step equation, and the linear error coefficient. -/
#check (_root_.gaussNewtonNormalMatrix :
  ∀ {m n : ℕ}, (Point n → Residual m) → Point n → MatrixN n)

#check (_root_.gaussNewtonNormalMatrix_eq :
  ∀ {m n : ℕ} (r : Point n → Residual m) (x : Point n),
    gaussNewtonNormalMatrix r x = (J[r](x))ᵀ * J[r](x))

#check (_root_.solvesGaussNewtonNormalEquation :
  ∀ {m n : ℕ}, (Point n → Residual m) → Point n → Point n → Prop)

#check (_root_.solvesGaussNewtonNormalEquation_iff :
  ∀ {m n : ℕ} (r : Point n → Residual m) (xk xNext : Point n),
    solvesGaussNewtonNormalEquation r xk xNext ↔
      (gaussNewtonNormalMatrix r xk).toEuclideanLin (xNext - xk) = -g[r](xk))

#check (_root_.gaussNewtonLinearErrorCoefficient :
  ∀ {m n : ℕ}, (Point n → Residual m) → Point n → ℝ)

#check (_root_.gaussNewtonLinearErrorCoefficient_eq :
  ∀ {m n : ℕ} (r : Point n → Residual m) (xStar : Point n),
    gaussNewtonLinearErrorCoefficient r xStar =
      ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖S[r](xStar)‖)

#check (_root_.gaussNewtonLinearErrorCoefficient_eq_zero_of_residual_eq_zero :
  ∀ {m n : ℕ} (r : Point n → Residual m) (xStar : Point n),
    r xStar = 0 → gaussNewtonLinearErrorCoefficient r xStar = 0)
