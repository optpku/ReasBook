/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import ReasLib.Optimization.LeastSquares.NormalEquation

open Matrix

-- Chapter 7 already uses `solvesGaussNewtonNormalEquation` as the owner for normal-equation
-- satisfaction. For the damped system, the primitive data is the Jacobian and the right-hand side
-- vector `g`, while the residual-form equation is the least-squares specialization
-- `g = Jᵀ.mulVec r`.

section

variable {m n : ℕ}

local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ
local notation "GradientVector" => Fin n → ℝ
local notation "ResidualVector" => Fin m → ℝ
local notation "StepVector" => Fin n → ℝ

#check @_root_.solvesLevenbergMarquardtNormalEquation

#check @_root_.solvesLevenbergMarquardtNormalEquation_iff

#check @_root_.solvesLevenbergMarquardtNormalEquation_residual_iff

end
