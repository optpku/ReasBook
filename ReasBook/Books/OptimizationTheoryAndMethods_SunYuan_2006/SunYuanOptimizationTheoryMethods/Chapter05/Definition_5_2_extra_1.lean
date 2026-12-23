/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1.Direction
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1.Parameters
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Symmetric
import ReasLib.Optimization.Broyden.BranchSpecializations
import ReasLib.Optimization.Broyden.HessianFamily
import ReasLib.Optimization.Broyden.CoordinateFamily

open Matrix

noncomputable section

-- Semantic recall: the Chapter 5 inverse-update owners `dfpInverseUpdate` and
-- `bfgsInverseUpdate`, together with `Matrix.toEuclideanLin`, `Matrix.vecMulVec`, and
-- `Matrix.PosDef`, are the relevant canonical APIs here. This item stays on the source-facing
-- matrix surface for the inverse- and Hessian-form Broyden updates.

section

variable {n : ℕ}

-- Local declaration justification (source-local notation): the source formulas in this item are
-- written repeatedly on the fixed Euclidean space `ℝ^n`, and this file keeps that notation local
-- rather than introducing a reusable owner-level alias.
local notation "Point" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): the source formulas in this item are
-- stated on one fixed real `n × n` matrix space, and the alias is used only to keep those local
-- source-facing statements readable.
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- `broydenStep` and `broydenSecant` are reused from `Algorithm_5_1_1`, the owner file of the
-- quasi-Newton run data.

#check @_root_.broydenClassInverseUpdate

#check @_root_.broydenClassInverseUpdate_eq_dfpInverseUpdate_add

#check @_root_.broydenClassInverseUpdate_eq_bfgsInverseUpdate_add

#check @_root_.broydenClassInverseUpdate_eq_explicit

#check @_root_.dfpInverseUpdate_mulVec

#check @_root_.broydenClassSR1Parameter

#check @_root_.broydenClassSR1Parameter_eq

#check @_root_.broydenClassDirection_outer_eq

#check @_root_.sr1Residual_outer_eq

#check @_root_.rankTwoUpdate_eq_broydenClassInverseUpdate

#check @_root_.broydenClassDirection_dotProduct_right

#check @_root_.broydenClassInverseUpdate_zero

#check @_root_.broydenClassInverseUpdate_one

#check @_root_.broydenClassInverseUpdate_eq_sr1Specialization

#check @_root_.BroydenClassHoshinoBranch

namespace BroydenClassHoshinoBranch

#check @_root_.BroydenClassHoshinoBranch.toReal

#check @_root_.BroydenClassHoshinoBranch.toReal_plus

#check @_root_.BroydenClassHoshinoBranch.toReal_minus

end BroydenClassHoshinoBranch

#check @_root_.broydenClassHoshinoParameter

#check @_root_.broydenClassHoshinoParameter_eq

#check @_root_.broydenClassInverseUpdate_eq_hoshinoSpecialization

#check @_root_.pairOuter_add_swap_isSymm

#check @_root_.outerSelf_isSymm

#check @_root_.broydenClassInverseUpdate_isSymm

#check @_root_.right_ne_zero_of_dotProduct_ne_zero

#check @_root_.posDef_dotProduct_mulVec_ne_zero

#check @_root_.dfpInverseUpdate_dotProduct_mulVec_eq_completedSquare

#check @_root_.dfpInverseUpdate_posDef_of_posDef_of_curvature_local

#check @_root_.broydenClassInverseUpdate_posDef

#check @_root_.broydenClassInverseUpdate_mulVec

#check @_root_.broydenClassHessianDirection

#check @_root_.broydenClassHessianDirection_eq

#check @_root_.broydenClassHessianExplicitUpdate

#check @_root_.broydenClassHessianUpdate

#check @_root_.bfgsHessianUpdate_eq_explicitBase

#check @_root_.dfpDualHessianUpdate_eq_bfgsHessianUpdate_add_hessianDirection

#check @_root_.broydenClassHessianUpdate_one_eq_dfpDualHessianUpdate

#check @_root_.broydenClassHessianUpdate_zero_eq_bfgsHessianUpdate

#check @_root_.broydenClassHessianUpdate_eq_explicitUpdate

#check @_root_.broydenClassHessianDirection_dotProduct_left

#check @_root_.broydenClassHessianUpdate_mulVec

end
