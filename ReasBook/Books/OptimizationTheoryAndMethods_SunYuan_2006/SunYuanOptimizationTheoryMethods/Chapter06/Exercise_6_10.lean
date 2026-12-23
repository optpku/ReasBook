/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_2
import ReasLib.Optimization.Algorithms.TrustRegion.WeightedSubproblem
import ReasLib.Optimization.Algorithms.TrustRegion.WeightedOptimality

noncomputable section

-- Semantic recall: `lean_leansearch` surfaced `Matrix.PosSemidef` as the canonical mathlib API
-- for the shifted Hessian condition, and the local Chapter 6 precedent keeps the trust-region
-- owner explicit on `EuclideanSpace ℝ (Fin n)` rather than importing sibling generated files.

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

#check @_root_.GeneralizedTrustRegionSubproblem

#check @_root_.GeneralizedTrustRegionSubproblem.quadraticModel

/-- A generalized trust-region subproblem coerces to its quadratic model. -/
instance : CoeFun (GeneralizedTrustRegionSubproblem n) (fun _ ↦ Point → ℝ) where
  coe P := P.quadraticModel

/-- Evaluating a generalized trust-region subproblem as a function agrees with its quadratic
model. -/
theorem GeneralizedTrustRegionSubproblem.coeFn_apply
    (P : GeneralizedTrustRegionSubproblem n) (s : Point) :
    P s = P.quadraticModel s :=
  rfl

#check @_root_.GeneralizedTrustRegionSubproblem.quadraticModel_eq

#check @_root_.GeneralizedTrustRegionSubproblem.weightedNorm

#check @_root_.GeneralizedTrustRegionSubproblem.weightedNorm_eq

#check @_root_.GeneralizedTrustRegionSubproblem.feasibleSet

#check @_root_.GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff

#check @_root_.GeneralizedTrustRegionSubproblem.IsSolution

#check @_root_.GeneralizedTrustRegionSubproblem.isSolution_iff_mem_feasibleSet_and_isMinOn

#check @_root_.GeneralizedTrustRegionSubproblem.isSolution_iff

#check @_root_.GeneralizedTrustRegionSubproblem.shiftedHessian

#check @_root_.GeneralizedTrustRegionSubproblem.IsOptimalityMultiplier

#check @_root_.GeneralizedTrustRegionSubproblem.isOptimalityMultiplier_iff

#check @_root_.GeneralizedTrustRegionSubproblem.scalingMatrix_isUnit

#check @_root_.GeneralizedTrustRegionSubproblem.scalingMatrixInv_isUnit

#check @_root_.GeneralizedTrustRegionSubproblem.scalingMatrix_mulVec_scalingMatrixInv_mulVec

#check @_root_.GeneralizedTrustRegionSubproblem.scalingMatrixInv_mulVec_scalingMatrix_mulVec

#check @_root_.GeneralizedTrustRegionSubproblem.standardizeStep

#check @_root_.GeneralizedTrustRegionSubproblem.destandardizeStep

#check @_root_.GeneralizedTrustRegionSubproblem.standardizeStep_ofLp

#check @_root_.GeneralizedTrustRegionSubproblem.destandardizeStep_ofLp

#check @_root_.GeneralizedTrustRegionSubproblem.norm_standardizeStep_eq_weightedNorm

#check @_root_.GeneralizedTrustRegionSubproblem.weightedNorm_destandardizeStep_eq

#check @_root_.GeneralizedTrustRegionSubproblem.standardizeStep_destandardizeStep

#check @_root_.GeneralizedTrustRegionSubproblem.destandardizeStep_standardizeStep

/-- Helper for Chapter06 Exercise 6.10: conjugating the symmetric Hessian approximation by the
inverse scaling matrix preserves symmetry. -/
theorem GeneralizedTrustRegionSubproblem.standardized_hessian_isSymm
    (P : GeneralizedTrustRegionSubproblem n) :
    (P.scalingMatrixInv.transpose * P.hessianApprox * P.scalingMatrixInv).IsSymm := by
  -- The transpose reverses the conjugation, and `B` is already symmetric.
  simpa [Matrix.IsSymm, Matrix.transpose_mul, Matrix.mul_assoc, P.hessianApprox_symm.eq]

#check @_root_.GeneralizedTrustRegionSubproblem.toTrustRegionSubproblem

#check @_root_.GeneralizedTrustRegionSubproblem.quadraticModel_eq_standardized_quadraticModel

#check @_root_.GeneralizedTrustRegionSubproblem.mem_feasibleSet_iff_standardized_mem_feasibleSet

#check @_root_.GeneralizedTrustRegionSubproblem.destandardizeStep_mem_feasibleSet_iff

#check @_root_.GeneralizedTrustRegionSubproblem.isSolution_iff_standardized_isSolution

#check @_root_.GeneralizedTrustRegionSubproblem.standardized_shiftedHessian_eq_conjugate

#check @_root_.GeneralizedTrustRegionSubproblem.standardized_shiftedHessian_mul_standardizeStep

#check @_root_.GeneralizedTrustRegionSubproblem.standardized_shiftedHessian_posSemidef_iff

#check @_root_.GeneralizedTrustRegionSubproblem.isSolution_iff_exists_multiplier

#check @_root_.GeneralizedTrustRegionSubproblem.isSolution_iff_exists_optimalityMultiplier

end
