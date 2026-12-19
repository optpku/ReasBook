/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import ReasLib.Optimization.Algorithms.NegativeCurvaturePivot

-- Semantic recall: `lean_leansearch` found `Pi.basisFun_apply`, confirming that
-- `Pi.single t 1` is the canonical term for the unit vector `e_t`.

/-- The unit vector `e_t` with `1` in the `t`-th component and `0` elsewhere. -/
def negativeCurvatureUnitVector {n : ℕ} (t : Fin n) : Fin n → ℝ :=
  Pi.single t 1

/-- Evaluate `negativeCurvatureUnitVector` componentwise. -/
@[simp] theorem negativeCurvatureUnitVector_apply {n : ℕ} (t j : Fin n) :
    negativeCurvatureUnitVector t j = if j = t then 1 else 0 := by
  by_cases h : j = t
  · simp [negativeCurvatureUnitVector, h]
  · simp [negativeCurvatureUnitVector, h]

#check @_root_.negativeCurvaturePivotScores

#check @_root_.negativeCurvaturePivotScores_apply

#check @_root_.negativeCurvaturePivotIsMinimal

#check @_root_.NegativeCurvaturePivotOutcome

#check @_root_.NegativeCurvaturePivotStep

/-- A `NegativeCurvaturePivotStep` canonically yields its Step 3 outcome. -/
instance {n : ℕ} {Lk : Matrix (Fin n) (Fin n) ℝ} {dDiag eDiag : Fin n → ℝ}
    (step : NegativeCurvaturePivotStep Lk dDiag eDiag) :
    CoeDep (NegativeCurvaturePivotStep Lk dDiag eDiag) step
      (NegativeCurvaturePivotOutcome Lk dDiag eDiag step.t) where
  coe := step.outcome

#check @_root_.NegativeCurvaturePivotStep.pivotScore_le
