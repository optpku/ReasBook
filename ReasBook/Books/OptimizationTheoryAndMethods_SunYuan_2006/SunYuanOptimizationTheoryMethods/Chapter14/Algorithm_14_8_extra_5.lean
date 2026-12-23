/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Definition_14_8_extra_1
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ReasLib.Optimization.Algorithms.Newton.Nonsmooth

noncomputable section

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "JacobianMap" => Point →L[ℝ] Point
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- The generalized-Jacobian owner is `Definition_14_8_extra_1.generalizedJacobian`, with the
-- matrix coordinate surface `generalizedJacobianMatrix` used here for Newton steps that invert
-- selected matrices.

#check @_root_.nonsmoothNewtonStep

#check @_root_.nonsmoothNewtonStep_eq

#check @_root_.NonsmoothNewtonMethod

namespace NonsmoothNewtonMethod

/-- A nonsmooth Newton method can be evaluated at stage `k` as its iterate `x_k`. -/
instance : CoeFun (NonsmoothNewtonMethod n) (fun _ ↦ ℕ → Point) where
  coe method := method.iterate

#check @_root_.NonsmoothNewtonMethod.initialPoint

#check @_root_.NonsmoothNewtonMethod.selectedOperator

theorem jacobianMapOfMatrix_eq_toEuclideanCLM (V : MatrixN) :
    jacobianMapOfMatrix V = (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] JacobianMap) V := by
  ext x i
  simp [jacobianMapOfMatrix]

@[simp] theorem jacobianMapOfMatrix_mul (A B : MatrixN) :
    jacobianMapOfMatrix (A * B) = jacobianMapOfMatrix A ∘L jacobianMapOfMatrix B := by
  rw [jacobianMapOfMatrix_eq_toEuclideanCLM, jacobianMapOfMatrix_eq_toEuclideanCLM,
    jacobianMapOfMatrix_eq_toEuclideanCLM]
  exact (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] JacobianMap).map_mul A B

@[simp] theorem jacobianMapOfMatrix_one :
    jacobianMapOfMatrix (1 : MatrixN) = ContinuousLinearMap.id ℝ Point := by
  ext x i
  simp [jacobianMapOfMatrix, Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- Evaluating `method` as a function returns its iterate sequence. -/
theorem coe_apply (method : NonsmoothNewtonMethod n) (k : ℕ) :
    method k = method.iterate k := rfl

#check @_root_.NonsmoothNewtonMethod.initialPoint_eq

#check @_root_.NonsmoothNewtonMethod.jacobianMatrixOfMap_selectedOperator

#check @_root_.NonsmoothNewtonMethod.selectedMatrix_mem_at

#check @_root_.NonsmoothNewtonMethod.exists_selectedJacobianMap

#check @_root_.NonsmoothNewtonMethod.selectedMatrix_nonsingular_at

#check @_root_.NonsmoothNewtonMethod.selectedOperator_mem_at

#check @_root_.NonsmoothNewtonMethod.selectedOperator_isInvertible_at

#check @_root_.NonsmoothNewtonMethod.selectedOperator_inverse_eq

#check @_root_.NonsmoothNewtonMethod.iterate_succ_eq

end NonsmoothNewtonMethod

#print axioms nonsmoothNewtonStep
#print axioms NonsmoothNewtonMethod

end
