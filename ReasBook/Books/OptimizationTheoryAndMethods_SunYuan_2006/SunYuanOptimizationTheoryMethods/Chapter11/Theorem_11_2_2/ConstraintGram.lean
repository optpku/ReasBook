/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_8
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_2_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1

noncomputable section

open scoped BigOperators Matrix.Norms.Frobenius

section Chapter11Theorem1122

variable {basicDim nonbasicDim : ℕ}

namespace VariableEliminationMethod

/-- The transpose Jacobian block `∂ c(x)ᵀ / ∂ x_B` at the split point `x = (x_B, x_N)`. -/
abbrev basicConstraintJacobianTransposeAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) :
    Matrix (Fin basicDim) (Fin basicDim) ℝ :=
  (constraintJacobianB (fun xB xN ↦ method.constraint (xB, xN)) x.1 x.2).transpose

/-- The transpose Jacobian block `∂ c(x)ᵀ / ∂ x_N` at the split point `x = (x_B, x_N)`. -/
abbrev nonbasicConstraintJacobianTransposeAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) :
    Matrix (Fin nonbasicDim) (Fin basicDim) ℝ :=
  (constraintJacobianN (fun xB xN ↦ method.constraint (xB, xN)) x.1 x.2).transpose

/-- The source matrix `((∇ c(x)ᵀ)ᵀ) * ∇ c(x)ᵀ`, written through the basic and nonbasic Step 2
transpose-Jacobian blocks. -/
def constraintGramAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim)
    (x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim)) :
    Matrix (Fin basicDim) (Fin basicDim) ℝ :=
  (method.basicConstraintJacobianTransposeAt x).transpose *
      method.basicConstraintJacobianTransposeAt x +
    (method.nonbasicConstraintJacobianTransposeAt x).transpose *
      method.nonbasicConstraintJacobianTransposeAt x

/-- The inverse of `((∇ c(x)ᵀ)ᵀ) * ∇ c(x)ᵀ` is uniformly bounded on the feasible set `X`. -/
def uniformlyBoundedConstraintGramInverse
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) : Prop :=
  ∃ C ∈ Set.Ici (0 : ℝ),
    ∀ x : EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim),
      x ∈ method.feasibleSet →
      IsUnit (Matrix.det (method.constraintGramAt x)) ∧
        ‖(method.constraintGramAt x)⁻¹‖ ≤ C

end VariableEliminationMethod

end Chapter11Theorem1122
