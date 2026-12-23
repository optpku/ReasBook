/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import Mathlib.Data.Real.Basic

noncomputable section

section

variable {n m : ℕ}

/-- The linearized constraint vector `c + Aᵀ d` of the SQP subproblem. -/
def linearizedConstraintValue
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  c + Matrix.toEuclideanLin A.transpose d

/-- Evaluating `linearizedConstraintValue c A d` gives the source affine constraint vector
`c + Aᵀ d`. -/
@[simp] theorem linearizedConstraintValue_apply
    (c : EuclideanSpace ℝ (Fin m))
    (A : Matrix (Fin n) (Fin m) ℝ)
    (d : EuclideanSpace ℝ (Fin n))
    (i : Fin m) :
    linearizedConstraintValue c A d i = c i + (Matrix.toEuclideanLin A.transpose d) i :=
  rfl

end
