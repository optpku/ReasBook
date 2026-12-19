/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.EuclideanData
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter07.Definition_7_1_extra_1
import ReasLib.Analysis.Calculus.LeastSquares
import Mathlib.Tactic.Recall

noncomputable section

open Matrix
open scoped BigOperators

/-- The ambient Euclidean residual space `ℝ^m` for the Chapter 7 least-squares setup. -/
abbrev Residual (m : ℕ) := EuclideanSpace ℝ (Fin m)

/-- The standard coordinate equivalence on the residual space `Residual m`. -/
noncomputable abbrev residualCoords (m : ℕ) := EuclideanSpace.equiv (Fin m) ℝ

section

variable {m n : ℕ}

#check @_root_.residualJacobianMatrix

#check @_root_.leastSquaresGradient

#check @_root_.residualCoordinateHessianMatrix

#check @_root_.leastSquaresCorrectionMatrix

#check @_root_.leastSquaresHessianMatrix


open scoped LeastSquares

recall _root_.leastSquaresGradient_eq_zero_of_residual_eq_zero (r : Point n → Residual m) (x : Point n) (hResidualZero : r x = 0) :
    g[r](x) = 0

recall _root_.leastSquaresCorrectionMatrix_eq_zero_of_residual_eq_zero (r : Point n → Residual m) (x : Point n) (hResidualZero : r x = 0) :
    S[r](x) = 0

end
