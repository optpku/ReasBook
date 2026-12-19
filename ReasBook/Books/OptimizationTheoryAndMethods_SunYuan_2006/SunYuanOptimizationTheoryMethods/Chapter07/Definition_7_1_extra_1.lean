/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Extr
import ReasLib.Analysis.Calculus.LeastSquares

noncomputable section

open scoped BigOperators

-- Semantic recall: `lean_leansearch` surfaced the canonical `EuclideanSpace` owner and norm/sum
-- identities, while nearby Chapter 3 and 5 files already formalize optimization problems on
-- `EuclideanSpace ℝ (Fin n)` with `EuclideanSpace.equiv` for coordinate formulas. This file keeps
-- that ambient representation for the book's `ℝ^n` and `ℝ^m` least-squares setup.

section

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Residual" => EuclideanSpace ℝ (Fin m)
local notation "residualCoords" => (EuclideanSpace.equiv (Fin m) ℝ)

#check @_root_.nonlinearLeastSquaresObjective

#check @_root_.nonlinearLeastSquaresObjective_eq_half_sum

#check @_root_.nonlinearLeastSquaresObjective_eq_half_norm_sq

#check @_root_.nonlinearLeastSquaresObjective_isMinOn_univ_of_residual_eq_zero

#check @_root_.ContDiff.nonlinearLeastSquaresObjective

#check @_root_.solvesResidualSystem

#check @_root_.solvesResidualSystem_iff_residualCoords_eq_zero

#check @_root_.solvesResidualSystem_iff_residual_eq_zero

#check @_root_.fittingResidual

#check @_root_.fittingResidual_apply

end
