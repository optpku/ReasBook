/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import ReasLib.LinearAlgebra.ThirdOrderTensor
import Mathlib.Tactic.Recall

noncomputable section

open scoped BigOperators

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Semantic recall: `lean_leansearch` surfaced abstract tensor-product contraction APIs, but
-- this item is a coordinate definition on `ℝ^n`, and nearby Chapter 6 files use the explicit
-- `EuclideanSpace ℝ (Fin n)` / matrix surface for finite-dimensional data.

#check @_root_.ThirdOrderTensor

#check @_root_.ThirdOrderTensor.horizontalFace

#check @_root_.ThirdOrderTensor.horizontalFace_apply

#check @_root_.ThirdOrderTensor.mulVecVec

#check @_root_.ThirdOrderTensor.mulVecVec_apply

#check @_root_.ThirdOrderTensor.mulVecVec_apply_eq_sum

/-- The Frobenius norm of a third-order tensor is the `ℓ²` norm of its coordinate array. -/
def ThirdOrderTensor.entrywiseFrobeniusNorm (T : ThirdOrderTensor n) : ℝ :=
  ‖WithLp.toLp 2 fun i : Fin n ↦ WithLp.toLp 2 fun j : Fin n ↦
      WithLp.toLp 2 fun k : Fin n ↦ T i j k‖

/-- Unfolding `T.entrywiseFrobeniusNorm` gives the ambient `ℓ²` norm on the tensor coordinates. -/
theorem ThirdOrderTensor.entrywiseFrobeniusNorm_eq (T : ThirdOrderTensor n) :
    T.entrywiseFrobeniusNorm = ‖WithLp.toLp 2 fun i : Fin n ↦ WithLp.toLp 2 fun j : Fin n ↦
      WithLp.toLp 2 fun k : Fin n ↦ T i j k‖ := rfl

end
