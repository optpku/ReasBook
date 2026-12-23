/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_3_2
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_5_2
import ReasLib.Optimization.Algorithms.NegativeCurvatureDirection

noncomputable section

#check @_root_.NegativeCurvaturePoint

section

variable {n : ℕ}

local notation "Point" => NegativeCurvaturePoint n
local notation "Hessian" => Matrix (Fin n) (Fin n) ℝ

-- Semantic recall: `lean_leansearch` points to `Mathlib.Analysis.Matrix.LDL` for `LDLᵀ`
-- factorizations, `modifiedCholeskySystemMatrix` now lives with the Gill-Murray factorization
-- owner in Algorithm 3.3.2, and Chapter 3 already owns the pivot-search data in
-- `NegativeCurvaturePivotStep`. This item keeps the source-facing modified Cholesky and
-- Algorithm 3.5.2 data explicit, since the source algorithm records one concrete run rather than
-- an existence API.

#check @_root_.negativeCurvatureSignCorrection

#check @_root_.negativeCurvatureSignCorrection_eq_self_of_inner_nonpos

#check @_root_.negativeCurvatureSignCorrection_eq_neg_of_inner_pos

#check @_root_.negativeCurvatureSignCorrection_dotProduct_nonpos

#check @_root_.NegativeCurvatureDirectionStep

#check @_root_.negativeCurvatureTerminalSmallGradient

#check @_root_.negativeCurvatureTerminalLineSearchFailure

#check @_root_.NegativeCurvatureDirectionMethodRun

/-- A run of the negative-curvature direction method can be used as its sequence of iterates. -/
instance {n : ℕ} {f : NegativeCurvaturePoint n → ℝ} :
    CoeFun (NegativeCurvatureDirectionMethodRun n f) (fun _ ↦ ℕ → NegativeCurvaturePoint n) where
  coe A := A.x

namespace NegativeCurvatureDirectionMethodRun

#check @_root_.NegativeCurvatureDirectionMethodRun.terminatedAt

#check @_root_.NegativeCurvatureDirectionMethodRun.terminatedAt_iff

#check @_root_.NegativeCurvatureDirectionMethodRun.step

#check @_root_.NegativeCurvatureDirectionMethodRun.terminatedAt_terminalIndex

end NegativeCurvatureDirectionMethodRun

end
