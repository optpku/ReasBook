/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_7_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

open scoped InnerProductSpace

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- Helper for Chapter05 Theorem 5.7.4: the realized inverse-history matrix obtained by folding
the inverse-BFGS update over the stored L-BFGS history from oldest to newest. -/
def lbfgsHistoryInverseMatrix
    (H0 : MatrixN) (history : List (LBFGS.CorrectionPair Point)) : MatrixN :=
  history.foldl (fun H entry ↦ bfgsInverseUpdate H entry.s entry.y) H0

/-- Helper for Chapter05 Theorem 5.7.4: the empty realized history leaves the inverse seed
matrix unchanged. -/
@[simp] theorem lbfgsHistoryInverseMatrix_nil
    (H0 : MatrixN) :
    lbfgsHistoryInverseMatrix H0 [] = H0 :=
  rfl

/-- Helper for Chapter05 Theorem 5.7.4: appending one newest correction pair applies one more
inverse-BFGS update to the realized inverse-history fold. -/
@[simp] theorem lbfgsHistoryInverseMatrix_snoc
    (H0 : MatrixN) (history : List (LBFGS.CorrectionPair Point))
    (entry : LBFGS.CorrectionPair Point) :
    lbfgsHistoryInverseMatrix H0 (history ++ [entry]) =
      bfgsInverseUpdate (lbfgsHistoryInverseMatrix H0 history) entry.s entry.y := by
  -- Re-express the fold over a snoc list so later proofs can induct on the realized history.
  simp [lbfgsHistoryInverseMatrix, List.foldl_append]

/-- Helper for Chapter05 Theorem 5.7.4: the singleton realized history is one inverse-BFGS
update of the seed matrix. -/
@[simp] theorem lbfgsHistoryInverseMatrix_singleton
    (H0 : MatrixN) (entry : LBFGS.CorrectionPair Point) :
    lbfgsHistoryInverseMatrix H0 [entry] =
      bfgsInverseUpdate H0 entry.s entry.y := by
  -- Specialize the snoc recursion to the empty history.
  simpa using lbfgsHistoryInverseMatrix_snoc H0 [] entry

/-- Helper for Chapter05 Theorem 5.7.4: the realized dual-history matrix obtained by folding the
DFP dual Hessian update over the stored L-BFGS history from oldest to newest. -/
def lbfgsHistoryDualMatrix
    (B0 : MatrixN) (history : List (LBFGS.CorrectionPair Point)) : MatrixN :=
  history.foldl (fun B entry ↦ dfpDualHessianUpdate B entry.s entry.y) B0

/-- Helper for Chapter05 Theorem 5.7.4: the empty realized history leaves the dual seed matrix
unchanged. -/
@[simp] theorem lbfgsHistoryDualMatrix_nil
    (B0 : MatrixN) :
    lbfgsHistoryDualMatrix B0 [] = B0 :=
  rfl

/-- Helper for Chapter05 Theorem 5.7.4: appending one newest correction pair applies one more
DFP dual update to the realized dual-history fold. -/
@[simp] theorem lbfgsHistoryDualMatrix_snoc
    (B0 : MatrixN) (history : List (LBFGS.CorrectionPair Point))
    (entry : LBFGS.CorrectionPair Point) :
    lbfgsHistoryDualMatrix B0 (history ++ [entry]) =
      dfpDualHessianUpdate (lbfgsHistoryDualMatrix B0 history) entry.s entry.y := by
  -- Re-express the dual fold over a snoc list for the companion inverse induction.
  simp [lbfgsHistoryDualMatrix, List.foldl_append]

/-- Helper for Chapter05 Theorem 5.7.4: the singleton realized dual history is one DFP dual
update of the seed matrix. -/
@[simp] theorem lbfgsHistoryDualMatrix_singleton
    (B0 : MatrixN) (entry : LBFGS.CorrectionPair Point) :
    lbfgsHistoryDualMatrix B0 [entry] =
      dfpDualHessianUpdate B0 entry.s entry.y := by
  -- Specialize the snoc recursion to the empty dual history.
  simpa using lbfgsHistoryDualMatrix_snoc B0 [] entry

/-- Helper for Chapter05 Theorem 5.7.4: the left rank-one projector appearing in the BFGS
compact formula acts on a test vector by subtracting the corresponding rank-one correction. -/
lemma rankOneProjector_apply
    (s y z : Point) (ρ : ℝ) :
    Matrix.toEuclideanLin (1 - ρ • Matrix.vecMulVec s y) z =
      z - (ρ * dotProduct y z) • s := by
  -- Expand the matrix action coordinatewise and collapse the outer product on `z`.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct,
    sub_eq_add_neg]
  ring

/-- Helper for Chapter05 Theorem 5.7.4: the scaled rank-one self-outer-product acts by the
expected scalar multiple of the stored step vector. -/
lemma scaledVecMulVecSelf_apply
    (s z : Point) (ρ : ℝ) :
    Matrix.toEuclideanLin (ρ • Matrix.vecMulVec s s) z =
      (ρ * dotProduct s z) • s := by
  -- Evaluate the scaled outer product on `z` and collect the common scalar factor.
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct]
  ring

end
