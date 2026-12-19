/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.PosDef
import ReasLib.Optimization.EqualityConstrained.QuadraticKKT
import Mathlib.Tactic.Recall

open Matrix

noncomputable section

-- Semantic recall: `lean_leansearch` surfaced `Matrix.PosDef` and
-- `Matrix.PosDef.isUnit` as the canonical positive-definite and nonsingularity API. This file
-- keeps the Chapter 9 owners `kktMatrix` and `IsReducedNullMatrix` explicit, but only their
-- positive-definiteness theorems stay specialized to `ℝ`.

section

variable {R : Type*} [Ring R]
variable {n m : ℕ}

#check @_root_.kktMatrix

#print axioms kktMatrix

#check @_root_.kktMatrix_eq

#check @_root_.SatisfiesEqualityConstrainedQpKKTSystem

#check @_root_.satisfiesEqualityConstrainedQpKKTSystem_iff

end

section

variable {R : Type*} [Semiring R]
variable {n m k : ℕ}

#check @_root_.IsReducedNullMatrix

#check @_root_.isReducedNullMatrix_iff

end

variable {n m k : ℕ}

local notation "PrimalPoint" => Fin n → ℝ
local notation "DualPoint" => Fin m → ℝ
local notation "ReducedPoint" => Fin k → ℝ
local notation "HessianMatrix" => Matrix (Fin n) (Fin n) ℝ
local notation "ConstraintMatrix" => Matrix (Fin n) (Fin m) ℝ
local notation "ReducedBasisMatrix" => Matrix (Fin n) (Fin k) ℝ

#check @_root_.kktMatrix_mulVec_sumElim_iff

#check @_root_.transpose_mul_reducedBasis_eq_zero
example (A : ConstraintMatrix) (Z : ReducedBasisMatrix) (hZ : IsReducedNullMatrix A Z) :
    A.transpose * Z = 0 := by
  apply _root_.transpose_mul_reducedBasis_eq_zero <;> assumption

/-- Helper for Chapter09 Theorem 9.3.2: any vector in the kernel of the KKT matrix must vanish. -/
lemma eq_zero_of_kktMatrix_mulVec_eq_zero
    (G : HessianMatrix) (A : ConstraintMatrix) (Z : ReducedBasisMatrix)
    (hA : Function.Injective A.mulVec) (hZ : IsReducedNullMatrix A Z)
    (hReduced : (Z.transpose * G * Z).PosDef)
    {y : Sum (Fin n) (Fin m) → ℝ} (hy : (kktMatrix G A).mulVec y = 0) :
    y = 0 := by
  let p : PrimalPoint := y ∘ Sum.inl
  let v : DualPoint := y ∘ Sum.inr
  have hy_decomp : y = Sum.elim p v := by
    funext i
    cases i <;> simp [p, v]
  have hy_block : (kktMatrix G A).mulVec (Sum.elim p v) =
      Sum.elim (0 : PrimalPoint) (0 : DualPoint) := by
    calc
      (kktMatrix G A).mulVec (Sum.elim p v) = (kktMatrix G A).mulVec y := by
        simpa [hy_decomp]
      _ = 0 := hy
      _ = Sum.elim (0 : PrimalPoint) (0 : DualPoint) := by
        ext i <;> cases i <;> rfl
  have hSystem : SatisfiesEqualityConstrainedQpKKTSystem G A 0 0 p v :=
    (kktMatrix_mulVec_sumElim_iff G A 0 0 p v).1 hy_block
  have hp_mem_ker : A.transpose.mulVec p = 0 := by
    -- Read off the dual block equation `-Aᵀ p = 0`.
    simpa using hSystem.dual_eq
  obtain ⟨u, hu⟩ := hZ.eq_mulVec p hp_mem_ker
  have hPrimal : G.mulVec p = A.mulVec v := sub_eq_zero.mp hSystem.primal_eq
  have hATZ : A.transpose * Z = 0 := transpose_mul_reducedBasis_eq_zero A Z hZ
  have hZTA : Z.transpose * A = 0 := by
    -- Transpose the previous identity to obtain the orthogonality rewrite `Zᵀ A = 0`.
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hATZ
  have hCompressed : (Z.transpose * G * Z).mulVec u = 0 := by
    -- Compress the primal equation by `Zᵀ` and eliminate the constraint term using `Zᵀ A = 0`.
    calc
      (Z.transpose * G * Z).mulVec u = Z.transpose.mulVec (G.mulVec (Z.mulVec u)) := by
        rw [Matrix.mul_assoc]
        simp [Matrix.mulVec_mulVec]
      _ = Z.transpose.mulVec (G.mulVec p) := by simp [hu]
      _ = Z.transpose.mulVec (A.mulVec v) := by rw [hPrimal]
      _ = (Z.transpose * A).mulVec v := by simp [Matrix.mulVec_mulVec]
      _ = 0 := by simp [hZTA]
  have hReducedInj : Function.Injective (Z.transpose * G * Z).mulVec :=
    Matrix.mulVec_injective_of_isUnit hReduced.isUnit
  have hu_zero : u = 0 := hReducedInj (by simpa using hCompressed)
  have hp_zero : p = 0 := by
    -- The reduced coordinates vanish, so the primal component vanishes as well.
    simpa [hu_zero] using hu.symm
  have hAv_zero : A.mulVec v = 0 := by
    -- Substitute `p = 0` back into the primal equation.
    simpa [hp_zero] using hPrimal.symm
  have hv_zero : v = 0 := hA (by simpa using hAv_zero)
  calc
    y = Sum.elim p v := hy_decomp
    _ = 0 := by
      ext i <;> cases i <;> simp [hp_zero, hv_zero]

#check @_root_.kktMatrix_isUnit_of_reducedHessian_posDef

#check @_root_.existsUnique_kktPair_of_reducedHessian_posDef
