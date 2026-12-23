/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_17
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_19.FrobeniusDFP
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

section Chapter05Lemma5419

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder
open DFPFrobenius (DFPHessianRun dfpErrorAngle
  dfpErrorAngle_eq_weightedRatio_of_den_ne_local toEuclideanLin_mul_apply)

-- This file reuses the Frobenius-based DFP owner layer from the item-owned
-- foundation module `Lemma_5_4_19/FrobeniusDFP`.

/-- Helper for Chapter05 Lemma 5.4.19: applying a nonsingular matrix after its inverse
Euclidean action recovers the original vector. -/
theorem toEuclideanLin_nonsingInv_cancel_right
    (M : MatrixN)
    (hMdet : IsUnit M.det)
    (s : Point) :
    Matrix.toEuclideanLin M (Matrix.toEuclideanLin M⁻¹ s) = s := by
  -- Apply `WithLp.ofLp` once so the cancellation becomes the matrix identity `M * M⁻¹ = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (M * M⁻¹).mulVec s.ofLp = (1 : MatrixN).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : MatrixN ↦ A.mulVec s.ofLp)
        (Matrix.mul_nonsing_inv_cancel_right
          M
          (1 : MatrixN)
          hMdet)
  simpa [Matrix.ofLp_toLpLin (2 : ENNReal) (2 : ENNReal), Matrix.mulVec_mulVec]
    using hmul

/-- Helper for Chapter05 Lemma 5.4.19: applying the inverse Euclidean action after a
nonsingular matrix action also recovers the original vector. -/
theorem toEuclideanLin_nonsingInv_cancel_left
    (M : MatrixN)
    (hMdet : IsUnit M.det)
    (s : Point) :
    Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M s) = s := by
  -- Collapse `M⁻¹ * M` to the identity before returning to the Euclidean-action spelling.
  calc
    Matrix.toEuclideanLin M⁻¹ (Matrix.toEuclideanLin M s)
        = Matrix.toEuclideanLin (M⁻¹ * M) s := by
            rw [toEuclideanLin_mul_apply]
    _ = s := by
          rw [Matrix.nonsing_inv_mul M hMdet]
          simp

/-- Helper for Chapter05 Lemma 5.4.19: a conjugated matrix action on a weighted step collapses
to one outer inverse-weight transport. -/
theorem conjugatedMatrix_apply_weightedStep_local
    (S B : MatrixN)
    (hSdet : IsUnit S.det)
    (s : Point) :
    Matrix.toEuclideanLin (S⁻¹ * B * S⁻¹) (Matrix.toEuclideanLin S s) =
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin B s) := by
  have hCancel :
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s) = s := by
    -- Cancel the fixed `S⁻¹ ∘ S` transport once so the remaining action stays in one spelling.
    apply WithLp.ofLp_injective
    have hmul :
        (S⁻¹ * S).mulVec s.ofLp = (1 : MatrixN).mulVec s.ofLp := by
      simpa using
        congrArg (fun A : MatrixN ↦ A.mulVec s.ofLp)
          (Matrix.nonsing_inv_mul S hSdet)
    simpa [Matrix.ofLp_toLpLin (2 : ENNReal) (2 : ENNReal), Matrix.mulVec_mulVec]
      using hmul
  -- Expand the conjugated matrix action and then collapse the middle `S⁻¹ ∘ S` pair.
  calc
    Matrix.toEuclideanLin (S⁻¹ * B * S⁻¹) (Matrix.toEuclideanLin S s)
        =
      Matrix.toEuclideanLin S⁻¹
        (Matrix.toEuclideanLin B (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s))) := by
          rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin B s) := by
          rw [hCancel]

/-- Helper for Chapter05 Lemma 5.4.19: pairing a matrix action against a second vector moves
the matrix to the transpose side of the Euclidean dot product. -/
theorem dotProduct_toEuclideanLin_eq_transpose_local
    (A : MatrixN)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both pairings to the same finite sum over matrix entries.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Chapter05 Lemma 5.4.19: a symmetric invertible weight preserves the secant
pairing after transporting one vector by `S` and the other by `S⁻¹`. -/
theorem dotProduct_weightedStep_weightedSecant_eq_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      dotProduct s y := by
  have hCancel :
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y) = y := by
    -- Cancel the fixed `S ∘ S⁻¹` transport once before comparing the two pairings.
    exact toEuclideanLin_nonsingInv_cancel_right S hSdet y
  calc
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)
        = dotProduct s (Matrix.toEuclideanLin S.transpose (Matrix.toEuclideanLin S⁻¹ y)) := by
            rw [dotProduct_toEuclideanLin_eq_transpose_local]
    _ = dotProduct s (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y)) := by
          rw [hSsymm.eq]
    _ = dotProduct s y := by
          rw [hCancel]

/-- Helper for Chapter05 Lemma 5.4.19: a symmetric matrix can be moved from the left input of
the Euclidean dot product to the right input. -/
theorem dotProduct_toEuclideanLin_eq_of_symm_local
    {M : MatrixN}
    (hMsymm : M.IsSymm)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin M u) v =
      dotProduct u (Matrix.toEuclideanLin M v) := by
  -- Rewrite the left action through the transpose and then use symmetry.
  calc
    dotProduct (Matrix.toEuclideanLin M u) v
        = dotProduct u (Matrix.toEuclideanLin M.transpose v) := by
            rw [dotProduct_toEuclideanLin_eq_transpose_local]
    _ = dotProduct u (Matrix.toEuclideanLin M v) := by
          rw [hMsymm.eq]

/-- Helper for Chapter05 Lemma 5.4.19: the rank-one matrix `u vᵀ` acts on a vector `w` by the
scalar `⟪v, w⟫` times `u`. -/
theorem toEuclideanLin_vecMulVec_apply_local
    (u v w : Point) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u v) w =
      (dotProduct v w) • u := by
  apply WithLp.ofLp_injective
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct,
    mul_comm, mul_left_comm, mul_assoc]

/-- Helper for Chapter05 Lemma 5.4.19: conjugating the rank-one projector `s yᵀ` by the fixed
symmetric weight `S` yields the weighted projector built from `S s` and `S⁻¹ y`. -/
theorem vecMulVec_weightedStep_weightedSecant_conj_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      S * Matrix.vecMulVec s y * S⁻¹ := by
  have hSinvSymm : (S⁻¹).IsSymm := by
    -- Symmetry is preserved by inversion.
    have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
      simpa [hSsymm.eq] using Matrix.transpose_nonsing_inv S
    exact hSinvTrans
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both actions on an arbitrary test vector after moving the symmetric weight once.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)) z
          = (dotProduct (Matrix.toEuclideanLin S⁻¹ y) z) • Matrix.toEuclideanLin S s := by
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
      _ = (dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • Matrix.toEuclideanLin S s := by
            rw [dotProduct_toEuclideanLin_eq_of_symm_local hSinvSymm]
      _ = Matrix.toEuclideanLin S
            ((dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • s) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin (S * Matrix.vecMulVec s y * S⁻¹) z := by
            have hApply :
                Matrix.toEuclideanLin (Matrix.vecMulVec s y) (Matrix.toEuclideanLin S⁻¹ z) =
                  (dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • s := by
              simpa using
                toEuclideanLin_vecMulVec_apply_local s y (Matrix.toEuclideanLin S⁻¹ z)
            rw [← hApply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Lemma 5.4.19: conjugating the rank-one projector `y sᵀ` by the fixed
symmetric weight `S` yields the weighted projector built from `S⁻¹ y` and `S s`. -/
theorem vecMulVec_weightedSecant_weightedStep_conj_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S⁻¹ y) (Matrix.toEuclideanLin S s) =
      S⁻¹ * Matrix.vecMulVec y s * S := by
  have hSinvSymm : (S⁻¹).IsSymm := by
    -- Symmetry is preserved by inversion.
    have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
      simpa [hSsymm.eq] using Matrix.transpose_nonsing_inv S
    exact hSinvTrans
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both actions on an arbitrary test vector after moving the symmetric weight once.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S⁻¹ y) (Matrix.toEuclideanLin S s)) z
          = (dotProduct (Matrix.toEuclideanLin S s) z) • Matrix.toEuclideanLin S⁻¹ y := by
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
      _ = (dotProduct s (Matrix.toEuclideanLin S z)) • Matrix.toEuclideanLin S⁻¹ y := by
            rw [dotProduct_toEuclideanLin_eq_of_symm_local hSsymm]
      _ = Matrix.toEuclideanLin S⁻¹
            ((dotProduct s (Matrix.toEuclideanLin S z)) • y) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin (S⁻¹ * Matrix.vecMulVec y s * S) z := by
            have hApply :
                Matrix.toEuclideanLin (Matrix.vecMulVec y s) (Matrix.toEuclideanLin S z) =
                  (dotProduct s (Matrix.toEuclideanLin S z)) • y := by
              simpa using
                toEuclideanLin_vecMulVec_apply_local y s (Matrix.toEuclideanLin S z)
            rw [← hApply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Lemma 5.4.19: conjugating the self-outer-product `s sᵀ` by the fixed
symmetric weight `S` yields the weighted self-outer-product of `S s`. -/
theorem vecMulVec_weightedStep_self_conj_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S s) =
      S * Matrix.vecMulVec s s * S := by
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both actions on an arbitrary test vector after moving the symmetric weight once.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S s)) z
          = (dotProduct (Matrix.toEuclideanLin S s) z) • Matrix.toEuclideanLin S s := by
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
      _ = (dotProduct s (Matrix.toEuclideanLin S z)) • Matrix.toEuclideanLin S s := by
            rw [dotProduct_toEuclideanLin_eq_of_symm_local hSsymm]
      _ = Matrix.toEuclideanLin S
            ((dotProduct s (Matrix.toEuclideanLin S z)) • s) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin (S * Matrix.vecMulVec s s * S) z := by
            have hApply :
                Matrix.toEuclideanLin (Matrix.vecMulVec s s) (Matrix.toEuclideanLin S z) =
                  (dotProduct s (Matrix.toEuclideanLin S z)) • s := by
              simpa using
                toEuclideanLin_vecMulVec_apply_local s s (Matrix.toEuclideanLin S z)
            rw [← hApply, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Lemma 5.4.19: a fixed invertible weight collapses a mixed
`S`/`S⁻¹` triple product to the single conjugation spelling `S * (A * H * C) * S`. -/
theorem weightedConjugation_mul_middle_local
    {S A H C : MatrixN}
    (hSdet : IsUnit S.det) :
    (S * A * S⁻¹) * (S * H * S) * (S⁻¹ * C * S) =
      S * (A * H * C) * S := by
  have hSinvS : S⁻¹ * S = (1 : MatrixN) := by
    -- The inner `S⁻¹ * S` pair cancels because the fixed weight is invertible.
    simpa using Matrix.nonsing_inv_mul S hSdet
  have hSSinv : S * S⁻¹ = (1 : MatrixN) := by
    -- The outer `S * S⁻¹` pair cancels for the same reason.
    simpa using
      Matrix.mul_nonsing_inv_cancel_right S (1 : MatrixN) hSdet
  -- Collapse the two inverse pairs one at a time so the product stays in one spelling world.
  calc
    (S * A * S⁻¹) * (S * H * S) * (S⁻¹ * C * S)
        = (((S * A) * S⁻¹) * (S * H * S)) * (S⁻¹ * C * S) := by
            simp [Matrix.mul_assoc]
    _ = ((S * A) * (S⁻¹ * (S * H * S))) * (S⁻¹ * C * S) := by
          simp [Matrix.mul_assoc]
    _ = ((S * A) * ((S⁻¹ * S) * H * S)) * (S⁻¹ * C * S) := by
          simp [Matrix.mul_assoc]
    _ = ((S * A) * (H * S)) * (S⁻¹ * C * S) := by
          rw [hSinvS]
          simp [Matrix.mul_assoc]
    _ = (S * (A * H) * S) * (S⁻¹ * C * S) := by
          simp [Matrix.mul_assoc]
    _ = (S * (A * H)) * (S * (S⁻¹ * C * S)) := by
          simp [Matrix.mul_assoc]
    _ = (S * (A * H)) * ((S * S⁻¹) * C * S) := by
          simp [Matrix.mul_assoc]
    _ = (S * (A * H)) * (C * S) := by
          rw [hSSinv]
          simp [Matrix.mul_assoc]
    _ = S * (A * H * C) * S := by
          simp [Matrix.mul_assoc]

/-- Helper for Chapter05 Lemma 5.4.19: conjugating one DFP Hessian update by the fixed square
root of `frobeniusDfpReferenceHessian h` gives the corresponding weighted BFGS stage. -/
theorem weightedBfgsStage_update_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let SInv : MatrixN := S⁻¹
    let Btilde : MatrixN := SInv * A.B k * SInv
    let s : Point := A.x (k + 1) - A.x k
    let y : Point := A.g (k + 1) - A.g k
    let sTilde : Point := Matrix.toEuclideanLin S s
    let yTilde : Point := Matrix.toEuclideanLin SInv y
    SInv * A.B (k + 1) * SInv = bfgsHessianUpdate Btilde sTilde yTilde := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set SInv : MatrixN := S⁻¹
  set Btilde : MatrixN := SInv * A.B k * SInv
  set s : Point := A.x (k + 1) - A.x k
  set y : Point := A.g (k + 1) - A.g k
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point := Matrix.toEuclideanLin SInv y
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is therefore invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the positive square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
    -- Inversion preserves symmetry for this fixed weight.
    simpa [hStrans] using Matrix.transpose_nonsing_inv S
  have hSinvSymm : (S⁻¹).IsSymm := hSinvTrans
  have hSinvDet : IsUnit (S⁻¹).det := Matrix.isUnit_nonsing_inv_det S hSdet
  have hBsymm : (A.B k).IsSymm := by
    -- Each stored DFP Hessian approximation is symmetric because it is positive definite.
    simpa [Matrix.isHermitian_iff_isSymm] using (A.matrices_posDef k).isHermitian
  have hBtildeSymm : Btilde.IsSymm := by
    -- Conjugating by the symmetric inverse square root preserves symmetry.
    change (SInv * A.B k * SInv).transpose = SInv * A.B k * SInv
    simp [SInv, Matrix.transpose_mul, Matrix.mul_assoc, hSinvTrans, hBsymm.eq]
  have hWeightedDen :
      dotProduct sTilde yTilde = dotProduct s y := by
    -- The fixed square-root transport preserves the secant denominator exactly.
    simpa [sTilde, yTilde, SInv] using
      dotProduct_weightedStep_weightedSecant_eq_local hSdet hSsymm s y
  have hWeightedAction :
      Matrix.toEuclideanLin Btilde sTilde =
        Matrix.toEuclideanLin SInv (Matrix.toEuclideanLin (A.B k) s) := by
    -- Transport the Hessian action through the conjugated weighted stage once.
    simpa [Btilde, sTilde, SInv] using
      conjugatedMatrix_apply_weightedStep_local S (A.B k) hSdet s
  have hWeightedQuadratic :
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) =
        dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
    -- The same transport preserves the quadratic denominator from the explicit update formula.
    calc
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)
          = dotProduct (Matrix.toEuclideanLin S s)
              (Matrix.toEuclideanLin SInv (Matrix.toEuclideanLin (A.B k) s)) := by
                rw [hWeightedAction]
      _ = dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
            simpa [sTilde, SInv] using
              dotProduct_weightedStep_weightedSecant_eq_local
                hSdet hSsymm s (Matrix.toEuclideanLin (A.B k) s)
  have hWeightedQuadraticMulVec :
      sTilde.ofLp ⬝ᵥ Btilde.mulVec sTilde.ofLp =
        s.ofLp ⬝ᵥ (A.B k).mulVec s.ofLp := by
    -- Rewrite the point-level quadratic denominator into the raw `mulVec` spelling used by the
    -- explicit-base owner.
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hWeightedQuadratic
  have hWeightedSecantOuter :
      Matrix.vecMulVec yTilde yTilde = SInv * Matrix.vecMulVec y y * SInv := by
    -- The secant rank-one term conjugates directly into weighted coordinates.
    simpa [yTilde, SInv] using
      vecMulVec_weightedStep_self_conj_local hSinvDet hSinvSymm y
  have hWeightedModelOuter :
      Matrix.vecMulVec
          (Matrix.toEuclideanLin Btilde sTilde)
          (Matrix.toEuclideanLin Btilde sTilde) =
        SInv *
          Matrix.vecMulVec
            (Matrix.toEuclideanLin (A.B k) s)
            (Matrix.toEuclideanLin (A.B k) s) *
          SInv := by
    -- The transported `B_k s_k` rank-one term has the same conjugation shape.
    calc
      Matrix.vecMulVec
          (Matrix.toEuclideanLin Btilde sTilde)
          (Matrix.toEuclideanLin Btilde sTilde)
          =
        Matrix.vecMulVec
          (Matrix.toEuclideanLin SInv (Matrix.toEuclideanLin (A.B k) s))
          (Matrix.toEuclideanLin SInv (Matrix.toEuclideanLin (A.B k) s)) := by
            rw [hWeightedAction]
      _ =
        SInv *
          Matrix.vecMulVec
            (Matrix.toEuclideanLin (A.B k) s)
            (Matrix.toEuclideanLin (A.B k) s) *
          SInv := by
            simpa [SInv] using
              vecMulVec_weightedStep_self_conj_local
                hSinvDet hSinvSymm (Matrix.toEuclideanLin (A.B k) s)
  have hWeightedModelOuterMulVec :
      Matrix.vecMulVec (Btilde.mulVec sTilde.ofLp) (Btilde.mulVec sTilde.ofLp) =
        SInv * Matrix.vecMulVec ((A.B k).mulVec s.ofLp) ((A.B k).mulVec s.ofLp) * SInv := by
    -- Rewrite the point-level transported rank-one term into the raw `mulVec` spelling used by
    -- the explicit-base owner.
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hWeightedModelOuter
  -- Rewrite the stored DFP stage through the canonical Hessian update, then conjugate each
  -- explicit-base term once into the `Btilde/sTilde/yTilde` spelling.
  rw [A.dfp_update k, dfpHessianUpdate_eq_bfgsHessianUpdate]
  rw [bfgsHessianUpdate_eq_explicitBase (A.B k) hBsymm s y]
  rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtildeSymm sTilde yTilde]
  rw [hWeightedDen, hWeightedQuadraticMulVec, hWeightedSecantOuter, hWeightedModelOuterMulVec]
  simpa [Btilde, SInv, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, sub_eq_add_neg]

/-- Helper for Chapter05 Lemma 5.4.19: in the fixed square-root coordinates of
`frobeniusDfpReferenceHessian h`, the weighted secant defect is exactly the transported frozen-Hessian
secant defect. -/
theorem sqrtWeightedSecantDiff_transport_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S (A.x (k + 1) - A.x k) =
      Matrix.toEuclideanLin S⁻¹
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)) := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Positive definiteness of the frozen Hessian makes its square root invertible.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSq : S * S = Gstar := by
    -- The fixed square root squares back to the frozen Hessian.
    simpa [S, Gstar, pow_two] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hMatrix :
      S⁻¹ * Gstar = S := by
    -- Collapse the single inverse/root transport once so later rewrites stay in one spelling.
    calc
      S⁻¹ * Gstar = S⁻¹ * (S * S) := by rw [hSq]
      _ = (S⁻¹ * S) * S := by simp [Matrix.mul_assoc]
      _ = (1 : MatrixN) * S := by rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S := by simp
  have hWeightedStep :
      Matrix.toEuclideanLin S (A.x (k + 1) - A.x k) =
        Matrix.toEuclideanLin S⁻¹
          (Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)) := by
    -- Rewrite the weighted step through the collapsed `S⁻¹ * Gstar = S` identity.
    symm
    calc
      Matrix.toEuclideanLin S⁻¹
          (Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k))
          =
        Matrix.toEuclideanLin (S⁻¹ * Gstar) (A.x (k + 1) - A.x k) := by
          rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin S (A.x (k + 1) - A.x k) := by
          rw [hMatrix]
  -- Replace the weighted step by the transported frozen-Hessian action, then use linearity.
  calc
    Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
        =
      Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S⁻¹
          (Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)) := by
            rw [hWeightedStep]
    _ =
      Matrix.toEuclideanLin S⁻¹
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)) := by
            symm
            exact
              LinearMap.map_sub
                (Matrix.toEuclideanLin S⁻¹)
                (A.g (k + 1) - A.g k)
                (Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k))

/-- Helper for Chapter05 Lemma 5.4.19: the realized DFP step is controlled by the local
error size `σ(xₖ, xₖ₊₁) = max {‖xₖ - x*‖, ‖xₖ₊₁ - x*‖}`. -/
theorem stepNorm_le_two_mul_sigma_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    ‖A.x (k + 1) - A.x k‖ ≤
      2 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
  -- Rewrite the step through the two local errors with respect to `x*`, then bound both terms by
  -- the same `max`.
  calc
    ‖A.x (k + 1) - A.x k‖ = ‖(A.x (k + 1) - h.xStar) - (A.x k - h.xStar)‖ := by
          simp
    _ ≤ ‖A.x (k + 1) - h.xStar‖ + ‖A.x k - h.xStar‖ := norm_sub_le _ _
    _ ≤ 2 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
          dsimp [frobeniusDfpSigma]
          nlinarith [le_max_left ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖,
            le_max_right ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖]

/-- Helper for Chapter05 Lemma 5.4.19: applying the inverse square-root weight to the weighted
DFP step recovers the original realized step. -/
theorem sqrtWeightedStep_recover_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)) =
      A.x (k + 1) - A.x k := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Positive definiteness of the frozen Hessian makes its square root invertible.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  -- Collapse the fixed `S⁻¹ * S` transport once and stay in the matrix-action spelling.
  calc
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k))
        = Matrix.toEuclideanLin (S⁻¹ * S) (A.x (k + 1) - A.x k) := by
            rw [toEuclideanLin_mul_apply]
    _ = A.x (k + 1) - A.x k := by
          rw [Matrix.nonsing_inv_mul S hSdet]
          simp

/-- Helper for Chapter05 Lemma 5.4.19: if a DFP iterate lies in the distinguished ball around
`x*`, then the local Hessian matrix at that iterate is exactly the Fréchet derivative of
`gradient f` there. -/
theorem gradientFderivAtIterate_onBall_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    (hxk : A.x k ∈ Metric.ball h.xStar h.ε) :
    fderiv ℝ (gradient f) (A.x k) =
      ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
        (quasiNewtonHessianMatrix f (A.x k))) := by
  have hxkD : A.x k ∈ D := h.ball_subset_domain hxk
  have hC2k : ContDiffAt ℝ 2 f (A.x k) := by
    -- Restrict the ambient `C²` regularity to the iterate inside the local ball.
    exact h.contDiffOn.contDiffAt (h.open_domain.mem_nhds hxkD)
  -- The Chapter 5 Hessian surface is exactly the derivative of `gradient f` at the iterate.
  exact (gradientHasFDerivAt_quasiNewtonHessianMatrix hC2k).fderiv

/-- Helper for Chapter05 Lemma 5.4.19: on a smaller ball around `x*`, the secant defect against
the frozen Hessian `∇²f(x*)` is bounded by `γ * σ(xₖ, xₖ₊₁) * ‖sₖ‖`. -/
theorem frozenSecantPerturbation_onBall_exact
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    ‖(A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin (frobeniusDfpReferenceHessian h) (A.x (k + 1) - A.x k)‖ ≤
      h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖ := by
  let sigma : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  have hxkε : A.x k ∈ Metric.ball h.xStar h.ε := by
    exact lt_of_lt_of_le hxk hρ
  have hxk1ε : A.x (k + 1) ∈ Metric.ball h.xStar h.ε := by
    exact lt_of_lt_of_le hxk1 hρ
  have hxkD : A.x k ∈ D := h.ball_subset_domain hxkε
  have hxk1D : A.x (k + 1) ∈ D := h.ball_subset_domain hxk1ε
  have hGateaux :
      ∀ z ∈ D,
        IsGateauxDerivativeWithinAt ℝ D (gradient f) z
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f z)) := by
    intro z hz d
    have hC2z : ContDiffAt ℝ 2 f z := by
      exact h.contDiffOn.contDiffAt (h.open_domain.mem_nhds hz)
    -- The gradient is differentiable on the open domain `D`, so its Gateaux derivative is the
    -- Fréchet derivative field used in the segment remainder estimate.
    exact
      ((gradientHasFDerivAt_quasiNewtonHessianMatrix hC2z).hasLineDerivAt d)
        |>.hasLineDerivWithinAt D
  have hsigma_nonneg : 0 ≤ sigma := by
    dsimp [sigma, frobeniusDfpSigma]
    positivity
  have hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f (A.x k + t • (A.x (k + 1) - A.x k)))) -
            ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
              (quasiNewtonHessianMatrix f h.xStar))‖ ≤
          h.γ * sigma := by
    intro t ht
    have ht_nonneg : 0 ≤ t := ht.1
    have ht_le_one : t ≤ 1 := ht.2
    have hseg_eq :
        A.x k + t • (A.x (k + 1) - A.x k) - h.xStar =
          (1 - t) • (A.x k - h.xStar) + t • (A.x (k + 1) - h.xStar) := by
      ext i
      simp
      ring
    have hseg_dist :
        ‖A.x k + t • (A.x (k + 1) - A.x k) - h.xStar‖ ≤ sigma := by
      calc
        ‖A.x k + t • (A.x (k + 1) - A.x k) - h.xStar‖
            =
          ‖(1 - t) • (A.x k - h.xStar) + t • (A.x (k + 1) - h.xStar)‖ := by
              rw [hseg_eq]
        _ ≤ ‖(1 - t) • (A.x k - h.xStar)‖ + ‖t • (A.x (k + 1) - h.xStar)‖ := norm_add_le _ _
        _ = (1 - t) * ‖A.x k - h.xStar‖ + t * ‖A.x (k + 1) - h.xStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr ht_le_one), abs_of_nonneg ht_nonneg]
        _ ≤ (1 - t) * sigma + t * sigma := by
              gcongr
              exact le_max_left _ _
              exact le_max_right _ _
        _ = sigma := by ring
    have hseg_mem_ball : A.x k + t • (A.x (k + 1) - A.x k) ∈ Metric.ball h.xStar h.ε := by
      have hsigma_lt_rho :
          sigma < ρ := by
        dsimp [sigma, frobeniusDfpSigma]
        exact max_lt_iff.mpr ⟨hxk, hxk1⟩
      have hseg_lt_ε :
          ‖A.x k + t • (A.x (k + 1) - A.x k) - h.xStar‖ < h.ε :=
        lt_of_le_of_lt hseg_dist (lt_of_lt_of_le hsigma_lt_rho hρ)
      simpa [Metric.mem_ball, dist_eq_norm] using hseg_lt_ε
    -- The derivative field stays within `γ * σ` of the frozen Hessian all along the secant
    -- segment.
    calc
      ‖((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f (A.x k + t • (A.x (k + 1) - A.x k)))) -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f h.xStar))‖
          =
        ‖quasiNewtonHessianMatrix f (A.x k + t • (A.x (k + 1) - A.x k)) -
            quasiNewtonHessianMatrix f h.xStar‖ := by
            simpa [map_sub] using
              Matrix.l2_opNorm_toEuclideanCLM
                (quasiNewtonHessianMatrix f (A.x k + t • (A.x (k + 1) - A.x k)) -
                  quasiNewtonHessianMatrix f h.xStar)
      _ ≤ h.γ * ‖A.x k + t • (A.x (k + 1) - A.x k) - h.xStar‖ := by
            simpa [norm_sub_rev] using
              h.hessian_lipschitz
                h.xStar
                (A.x k + t • (A.x (k + 1) - A.x k))
                h.xStar_mem_ball
                hseg_mem_ball
      _ ≤ h.γ * sigma := by
            gcongr
  -- Apply the Chapter 1 segment derivative estimate directly to `gradient f` on the secant
  -- segment from `xₖ` to `xₖ₊₁`.
  have hgk : gradient f (A.x k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hgk1 : gradient f (A.x (k + 1)) = A.g (k + 1) := by
    simpa using (A.hasGradientAt (k + 1)).gradient
  have hSecant :=
    norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
      (gradient f)
      (fun z ↦
        (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f z))
      h.convex_domain
      hGateaux
      hbound
      hxk1D
      hxkD
  calc
    ‖(A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin (frobeniusDfpReferenceHessian h) (A.x (k + 1) - A.x k)‖
        =
      ‖gradient f (A.x (k + 1)) - gradient f (A.x k) -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (frobeniusDfpReferenceHessian h)) (A.x (k + 1) - A.x k)‖ := by
            rw [hgk1, hgk, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
            rfl
    _ ≤ h.γ * sigma * ‖A.x (k + 1) - A.x k‖ := hSecant

/-- Helper for Chapter05 Lemma 5.4.19: transporting the exact frozen-Hessian secant defect
through the fixed inverse square root contributes only one factor `‖S⁻¹‖`. -/
theorem weightedFrozenSecantPerturbation_onBall
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)‖ ≤
      ‖S⁻¹‖ * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖ := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  let c : ℝ := ‖S⁻¹‖
  have hTransportNorm :
      ‖Matrix.toEuclideanLin S⁻¹
          ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k))‖ ≤
        c *
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ := by
    -- The fixed inverse square root acts on the secant defect with its operator norm only.
    simpa [c, Matrix.toEuclideanLin_apply] using
      Matrix.l2_opNorm_mulVec
        S⁻¹
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k))
  -- Rewrite the weighted defect through the dedicated transport identity and then apply the
  -- exact frozen-Hessian secant bound.
  calc
    ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)‖
        =
      ‖Matrix.toEuclideanLin S⁻¹
          ((A.g (k + 1) - A.g k) -
            Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k))‖ := by
            rw [sqrtWeightedSecantDiff_transport_local h A k]
    _ ≤ ‖S⁻¹‖ *
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ :=
        hTransportNorm
    _ ≤ ‖S⁻¹‖ *
          (h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖) := by
            have hFrozen :
                ‖(A.g (k + 1) - A.g k) -
                    Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ ≤
                  h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar *
                    ‖A.x (k + 1) - A.x k‖ := by
              simpa [Gstar] using
                frozenSecantPerturbation_onBall_exact h A k hρ hxk hxk1
            have hmul :
                c *
                    ‖(A.g (k + 1) - A.g k) -
                        Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ ≤
                  c *
                    (h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar *
                      ‖A.x (k + 1) - A.x k‖) := by
              have hSnonneg : 0 ≤ c := by
                -- The frozen inverse square-root norm is nonnegative by definition.
                dsimp [c]
                rw [← Matrix.l2_opNorm_toEuclideanCLM (S⁻¹ : MatrixN)]
                simpa using (Matrix.toEuclideanCLM (S⁻¹ : MatrixN)).opNorm_nonneg
              exact mul_le_mul_of_nonneg_left hFrozen hSnonneg
            simpa [c, mul_assoc] using hmul
    _ = ‖S⁻¹‖ * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖ := by
          ring

/-- Helper for Chapter05 Lemma 5.4.19: one can shrink the neighborhood witness from
`frobeniusDfpOneThirdConditionInNeighborhood h` to a positive radius on which the weighted secant-error
coefficient `‖S⁻¹‖² * γ * σ` already lies in `[0, 1 / 3]`. -/
theorem chooseLemma5419RadiusLocal
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : frobeniusDfpOneThirdConditionInNeighborhood h) :
    let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
    ∃ ρ > 0, ρ ≤ h.ε ∧
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  dsimp
  set S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
  let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
  let c : ℝ := c0 + 1
  rcases h_oneThird with ⟨ρ0, hρ0_pos, _hTail⟩
  have hc0_nonneg : 0 ≤ c0 := by
    positivity
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith
  let ρ : ℝ := min ρ0 (min h.ε ((3 * c)⁻¹))
  have hρ_pos : 0 < ρ := by
    have hcut_pos : 0 < (3 * c)⁻¹ := by
      exact inv_pos.mpr (by positivity)
    dsimp [ρ]
    exact lt_min hρ0_pos (lt_min h.ε_pos hcut_pos)
  refine ⟨ρ, hρ_pos, ?_⟩
  constructor
  · -- Keep the chosen ball inside the distinguished `ε`-ball from the standing assumptions.
    dsimp [ρ]
    exact (min_le_right ρ0 (min h.ε ((3 * c)⁻¹))).trans (min_le_left h.ε ((3 * c)⁻¹))
  · intro x xNext hx hxNext
    have hsigma_lt : frobeniusDfpSigma x xNext h.xStar < ρ := by
      have hxnorm : ‖x - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxNextNorm : ‖xNext - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxNext
      dsimp [frobeniusDfpSigma]
      exact max_lt_iff.mpr ⟨hxnorm, hxNextNorm⟩
    have hρ_nonneg : 0 ≤ ρ := le_of_lt hρ_pos
    have hc0_le_c : c0 ≤ c := by
      dsimp [c]
      linarith
    have hσ_nonneg : 0 ≤ frobeniusDfpSigma x xNext h.xStar := by
      dsimp [frobeniusDfpSigma]
      positivity
    have hσ_le_ρ : frobeniusDfpSigma x xNext h.xStar ≤ ρ := le_of_lt hsigma_lt
    have hρ_le_cut : ρ ≤ (3 * c)⁻¹ := by
      dsimp [ρ]
      exact (min_le_right ρ0 (min h.ε ((3 * c)⁻¹))).trans (min_le_right h.ε ((3 * c)⁻¹))
    have hupper_cut : c * ρ ≤ 1 / 3 := by
      have hmul :
          c * ρ ≤ c * ((3 * c)⁻¹) := by
        exact mul_le_mul_of_nonneg_left hρ_le_cut (le_of_lt hc_pos)
      have hcollapse : c * ((3 * c)⁻¹) = (1 / 3 : ℝ) := by
        field_simp [hc_pos.ne']
      exact hmul.trans_eq hcollapse
    have hupper :
        c0 * frobeniusDfpSigma x xNext h.xStar ≤ (1 / 3 : ℝ) := by
      calc
        c0 * frobeniusDfpSigma x xNext h.xStar ≤ c0 * ρ := by
              exact mul_le_mul_of_nonneg_left hσ_le_ρ hc0_nonneg
        _ ≤ c * ρ := by
              exact mul_le_mul_of_nonneg_right hc0_le_c hρ_nonneg
        _ ≤ (1 / 3 : ℝ) := hupper_cut
    constructor
    · exact mul_nonneg hc0_nonneg hσ_nonneg
    · simpa [c0] using hupper

/-- Helper for Chapter05 Lemma 5.4.19: the original Hessian-model defect vector is exactly the
fixed square-root transport of the weighted defect vector `(B̃ₖ - 1) s̃ₖ`. -/
theorem sqrtConjugatedDefect_transport_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
    let s : Point := A.x (k + 1) - A.x k
    let sTilde : Point := Matrix.toEuclideanLin S s
    Matrix.toEuclideanLin (Btilde - 1) sTilde =
      Matrix.toEuclideanLin S⁻¹
        (Matrix.toEuclideanLin (A.B k - Gstar) s) := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set s : Point := A.x (k + 1) - A.x k
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Positive definiteness of the frozen Hessian makes its square root invertible.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hSq : S * S = Gstar := by
    -- The fixed square root squares back to the frozen Hessian `G*`.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating `G* = S * S` by `S⁻¹` collapses to the identity matrix.
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : MatrixN) * S) * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            simpa using
              (Matrix.mul_nonsing_inv_cancel_right S (1 : MatrixN) hSdet)
  -- Rewrite the weighted defect as the conjugated original defect before transporting its action.
  calc
    Matrix.toEuclideanLin (S⁻¹ * A.B k * S⁻¹ - 1) (Matrix.toEuclideanLin S s)
        = Matrix.toEuclideanLin
            (S⁻¹ * A.B k * S⁻¹ - S⁻¹ * Gstar * S⁻¹)
            (Matrix.toEuclideanLin S s) := by
              rw [hConjGstar]
    _ = Matrix.toEuclideanLin (S⁻¹ * (A.B k - Gstar) * S⁻¹) (Matrix.toEuclideanLin S s) := by
          simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = Matrix.toEuclideanLin S⁻¹
          (Matrix.toEuclideanLin (A.B k - Gstar) s) := by
          simpa using
            conjugatedMatrix_apply_weightedStep_local S (A.B k - Gstar) hSdet s

/-- Helper for Chapter05 Lemma 5.4.19: on the chosen local ball, the weighted secant residual
is bounded by `βₖ ‖s̃ₖ‖` for a coefficient `βₖ ∈ [0, 1 / 3]`. -/
theorem weightedSecantRelativeBoundOnBallLocal
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ ∧ βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  have hBetaIcc : βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    simpa [Gstar, S, βk] using hβ (A.x k) (A.x (k + 1)) hxk hxk1
  have hRecover :
      Matrix.toEuclideanLin S⁻¹ sTilde = A.x (k + 1) - A.x k := by
    -- Collapse the fixed `S⁻¹ ∘ S` transport once before bounding the step norm.
    simpa [Gstar, S, sTilde] using
      sqrtWeightedStep_recover_local h A k
  have hStepNorm :
      ‖A.x (k + 1) - A.x k‖ ≤ ‖S⁻¹‖ * ‖sTilde‖ := by
    -- The inverse square-root contributes only its operator norm to the recovered step.
    calc
      ‖A.x (k + 1) - A.x k‖ = ‖Matrix.toEuclideanLin S⁻¹ sTilde‖ := by
            rw [hRecover]
      _ ≤ ‖S⁻¹‖ * ‖sTilde‖ := by
            simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S⁻¹ sTilde
  have hPert := weightedFrozenSecantPerturbation_onBall h A k hρ hxk hxk1
  have hMain :
      ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
    -- First use the transported frozen secant bound, then rewrite the step norm through `sTilde`.
    calc
      ‖yTilde - sTilde‖
          ≤ ‖S⁻¹‖ * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar *
              ‖A.x (k + 1) - A.x k‖ := by
                simpa [Gstar, S, sTilde, yTilde] using hPert
      _ ≤ ‖S⁻¹‖ * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar *
            (‖S⁻¹‖ * ‖sTilde‖) := by
              have hcoef_nonneg :
                  0 ≤ ‖S⁻¹‖ * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
                have hSInvNonneg : 0 ≤ ‖(S⁻¹ : MatrixN)‖ := by
                  rw [← Matrix.l2_opNorm_toEuclideanCLM (S⁻¹ : MatrixN)]
                  simpa using (Matrix.toEuclideanCLM (S⁻¹ : MatrixN)).opNorm_nonneg
                exact mul_nonneg (mul_nonneg hSInvNonneg h.gamma_nonneg) (by
                  dsimp [frobeniusDfpSigma]
                  positivity)
              exact mul_le_mul_of_nonneg_left hStepNorm hcoef_nonneg
      _ = βk * ‖sTilde‖ := by
            dsimp [βk]
            ring
  exact ⟨hMain, hBetaIcc⟩

/-- Helper for Chapter05 Lemma 5.4.19: on the chosen local ball, the weighted secant pair has
explicitly positive curvature denominators, so later `field_simp` steps can carry them as named
hypotheses instead of reopening the weighted transport algebra. -/
theorem weightedCurvatureDenominatorsLocal
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    sTilde ≠ 0 ∧
      0 < dotProduct sTilde yTilde ∧
      dotProduct yTilde sTilde ≠ 0 ∧
      0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  set s : Point := A.x (k + 1) - A.x k
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  rcases weightedSecantRelativeBoundOnBallLocal h A k hρ hβ hxk hxk1 with
    ⟨hRes, hBetaIcc⟩
  have hResTilde : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
    -- Rewrite the weighted residual once into the `yTilde - sTilde` spelling expected by
    -- Lemma 5.4.17.
    change
      ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) - Matrix.toEuclideanLin S s‖ ≤
        βk * ‖Matrix.toEuclideanLin S s‖
    simpa [Gstar, S, s, βk] using hRes
  have hBetaLtOne : βk < 1 := by
    nlinarith [hBetaIcc.2]
  have hsTildeRecover :
      Matrix.toEuclideanLin S⁻¹ sTilde = s := by
    -- Collapse the fixed `S⁻¹ ∘ S` transport once before passing nonzeroness to the weighted
    -- step.
    simpa [Gstar, S, s, sTilde] using
      sqrtWeightedStep_recover_local h A k
  have hsNe : s ≠ 0 := by
    simpa [s] using A.step_ne_zero k
  have hsTildeNe : sTilde ≠ 0 := by
    intro hsTildeZero
    exact hsNe <| by simpa [hsTildeZero] using hsTildeRecover.symm
  have hSecantPos :
      0 < dotProduct sTilde yTilde := by
    -- Treat the weighted secant data as the `M = 1` instance of Lemma 5.4.17.
    simpa [sTilde, yTilde] using
      curvaturePairing_pos_of_inverseSecantResidual_le
        (1 : MatrixN)
        (by simp)
        (by simp)
        βk
        hBetaLtOne
        sTilde
        yTilde
        (by simpa using hResTilde)
        (by simpa using hsTildeNe)
  have hSecantNe :
      dotProduct yTilde sTilde ≠ 0 := by
    -- The same relative residual bound supplies the nonzero secant denominator.
    simpa [sTilde, yTilde] using
      curvaturePairing_ne_zero_of_inverseSecantResidual_le
        (1 : MatrixN)
        (by simp)
        (by simp)
        βk
        hBetaLtOne
        sTilde
        yTilde
        (by simpa using hResTilde)
        (by simpa using hsTildeNe)
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the frozen square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hWeightedAction :
      Matrix.toEuclideanLin Btilde sTilde =
        Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (A.B k) s) := by
    -- Transport the Hessian action through the conjugated weighted stage once.
    simpa [Btilde, sTilde] using
      conjugatedMatrix_apply_weightedStep_local S (A.B k) hSdet s
  have hWeightedQuadratic :
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) =
        dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
    -- The same square-root transport preserves the quadratic denominator from the explicit BFGS
    -- formula.
    calc
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)
          = dotProduct (Matrix.toEuclideanLin S s)
              (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (A.B k) s)) := by
                rw [hWeightedAction]
      _ = dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
            simpa [sTilde] using
              dotProduct_weightedStep_weightedSecant_eq_local
                hSdet
                hSsymm
                s
                (Matrix.toEuclideanLin (A.B k) s)
  have hQuadraticPos :
      0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
    -- Move the weighted quadratic denominator back to the original DFP step quadratic form once.
    calc
      0 < dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
            simpa [s] using A.step_quadratic_pos k
      _ = dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
            rw [← hWeightedQuadratic]
  exact ⟨hsTildeNe, hSecantPos, hSecantNe, hQuadraticPos⟩

/-- Helper for Chapter05 Lemma 5.4.19: the frozen weighted step size is controlled by the local
error scale `σk = max {‖xk - x*‖, ‖x{k+1} - x*‖}` up to the fixed square-root weight `S`. -/
theorem weightedStepNorm_le_two_mul_sigma_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    ‖sTilde‖ ≤ 2 * ‖S‖ * σk := by
  dsimp [frobeniusDfpSigma]
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set s : Point := A.x (k + 1) - A.x k
  set sTilde : Point := Matrix.toEuclideanLin S s
  have hAction : ‖sTilde‖ ≤ ‖S‖ * ‖s‖ := by
    -- The fixed square-root weight contributes only its operator norm to the frozen step.
    simpa [sTilde, Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S s
  have hStep :
      ‖s‖ ≤ ‖A.x (k + 1) - h.xStar‖ + ‖A.x k - h.xStar‖ := by
    -- Rewrite the realized step as a difference of the two local error vectors and apply the
    -- triangle inequality once.
    have hsRewrite :
        s = (A.x (k + 1) - h.xStar) - (A.x k - h.xStar) := by
      dsimp [s]
      abel_nf
    rw [hsRewrite]
    exact norm_sub_le _ _
  have hSnonneg : 0 ≤ ‖S‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM S]
    simpa using (Matrix.toEuclideanCLM S).opNorm_nonneg
  have hxk_le :
      ‖A.x k - h.xStar‖ ≤ max ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖ := by
    exact le_max_left _ _
  have hxk1_le :
      ‖A.x (k + 1) - h.xStar‖ ≤ max ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖ := by
    exact le_max_right _ _
  calc
    ‖sTilde‖ ≤ ‖S‖ * ‖s‖ := hAction
    _ ≤ ‖S‖ * (‖A.x (k + 1) - h.xStar‖ + ‖A.x k - h.xStar‖) := by
          exact mul_le_mul_of_nonneg_left hStep hSnonneg
    _ ≤ ‖S‖ * (max ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖ +
          max ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖) := by
            gcongr
    _ = 2 * ‖S‖ * max ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖ := by
          ring

/-- Helper for Chapter05 Lemma 5.4.19: rewrite the dual DFP defect in the direct residual form
based on `r = v - B u` before introducing any projector-side estimates. -/
theorem dfpDualDefectSplitCoreLocal
    (B : MatrixN) (hB : Matrix.IsSymm B) (u v : Point) :
    let r : Point := v - Matrix.toEuclideanLin B u
    dfpDualHessianUpdate B u v - 1 =
      (B - 1) +
        (dotProduct v u)⁻¹ • (Matrix.vecMulVec r v + Matrix.vecMulVec v r) -
        (dotProduct r u * (dotProduct v u)⁻¹ * (dotProduct v u)⁻¹) • Matrix.vecMulVec v v := by
  dsimp
  -- Use the owner residual form directly before introducing any projector-side algebra.
  calc
    dfpDualHessianUpdate B u v - 1
        = (B +
            (dotProduct v u)⁻¹ •
                (Matrix.vecMulVec (v - Matrix.toEuclideanLin B u) v +
                  Matrix.vecMulVec v (v - Matrix.toEuclideanLin B u)) -
              (dotProduct (v - Matrix.toEuclideanLin B u) u *
                  (dotProduct v u)⁻¹ * (dotProduct v u)⁻¹) •
                Matrix.vecMulVec v v) - 1 := by
            rw [dfpDualHessianUpdate_eq_residualForm B u v hB]
    _ =
      (B - 1) +
        (dotProduct v u)⁻¹ •
            (Matrix.vecMulVec (v - Matrix.toEuclideanLin B u) v +
              Matrix.vecMulVec v (v - Matrix.toEuclideanLin B u)) -
          (dotProduct (v - Matrix.toEuclideanLin B u) u *
              (dotProduct v u)⁻¹ * (dotProduct v u)⁻¹) •
            Matrix.vecMulVec v v := by
              abel_nf

/-- Helper for Chapter05 Lemma 5.4.19: rewrite the BFGS defect as the dual DFP defect minus the
direct dual-minus-BFGS correction before taking norms. -/
theorem bfgsDefectViaDfpDualCoreLocal
    (B : MatrixN) (u v : Point) :
    bfgsHessianUpdate B u v - 1 =
      (dfpDualHessianUpdate B u v - 1) -
        (dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v) := by
  -- Repackage the target as the dual defect minus the direct correction before any norm bound.
  abel_nf

/-- Helper for Chapter05 Lemma 5.4.19: after rewriting the dual DFP defect through the direct
residual form, the whole expression collapses to the source projector term `Qᵀ E Q` plus the two
explicit residual rank-one terms built from `v - u`. -/
theorem dfpDualDefect_eq_projectedCore_plus_residuals_local
    (B : MatrixN) (hB : Matrix.IsSymm B) (u v : Point) :
    let E : MatrixN := B - 1
    let ρ : ℝ := dotProduct v u
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    dfpDualHessianUpdate B u v - 1 =
      Q.transpose * E * Q +
        ρ⁻¹ • Matrix.vecMulVec (v - u) v +
        (ρ⁻¹ • Matrix.vecMulVec v (v - u)) * Q := by
  -- Route correction: keep the dual defect in the canonical projector spelling instead of the
  -- older explicit correction-bundle normal form.
  dsimp
  rw [dfpDualDefectSplitCoreLocal B hB u v]
  ext i j
  simp [Matrix.transpose_vecMulVec, Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMulVec_apply, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
  have hVecMul :
      Matrix.vecMul u.ofLp B = B.mulVec u.ofLp := by
    simpa [hB.eq] using Matrix.vecMul_transpose B u.ofLp
  have hQuad :
      dotProduct (B.mulVec u.ofLp) u.ofLp = dotProduct (Matrix.vecMul u.ofLp B) u.ofLp := by
    calc
      dotProduct (B.mulVec u.ofLp) u.ofLp = dotProduct u.ofLp (B.mulVec u.ofLp) := by
            rw [dotProduct_comm]
      _ = dotProduct u.ofLp (B.transpose.mulVec u.ofLp) := by
            rw [hB.eq]
      _ = dotProduct u.ofLp (B.mulVec u.ofLp) := by
            simpa [hB.eq]
      _ = dotProduct (Matrix.vecMul u.ofLp B) u.ofLp := by
            rw [Matrix.dotProduct_mulVec]
  rw [hVecMul] at hQuad ⊢
  rw [hQuad]
  ring_nf

/-- Helper for Chapter05 Lemma 5.4.19: multiplying the weighted DFP defect norm by the
normalized angle `dfpErrorAngle` recovers the transported defect ratio
`‖(B̃ - 1) s̃‖ / ‖s̃‖`. -/
theorem weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
    (G B : MatrixN) (s : Point) :
    let S : MatrixN := CFC.sqrt G
    frobeniusDfpSqrtWeightedMatrixNorm G (B - G) * dfpErrorAngle G B s =
      ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
          (Matrix.toEuclideanLin S s)‖ /
        ‖Matrix.toEuclideanLin S s‖ := by
  dsimp
  by_cases hden :
      frobeniusDfpSqrtWeightedMatrixNorm G (B - G) *
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ =
        0
  · -- On the guarded zero branch, either the weighted defect vanishes or the weighted step does.
    rcases mul_eq_zero.mp hden with hNorm | hStep
    · -- A zero weighted defect norm forces the transported defect matrix itself to vanish.
      have hMatrixZero :
          ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN)) = 0 := by
        -- Compare against the Frobenius norm spelling used by `frobeniusDfpSqrtWeightedMatrixNorm`.
        let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
        simpa [frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using hNorm
      simp [dfpErrorAngle, hden, hMatrixZero]
    · -- A zero weighted step makes the transported defect ratio vanish directly.
      simp [dfpErrorAngle, hden, hStep]
  · have hAngleEq :
        dfpErrorAngle G B s =
          ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
              (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
            (frobeniusDfpSqrtWeightedMatrixNorm G (B - G) *
              ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖) := by
      -- Away from the guard, the localized angle is exactly the weighted defect ratio.
      simpa using dfpErrorAngle_eq_weightedRatio_of_den_ne_local G B s hden
    rcases mul_ne_zero_iff.mp hden with ⟨hNormNe, hStepNe⟩
    calc
      frobeniusDfpSqrtWeightedMatrixNorm G (B - G) * dfpErrorAngle G B s
          =
        frobeniusDfpSqrtWeightedMatrixNorm G (B - G) *
          (‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
              (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
            (frobeniusDfpSqrtWeightedMatrixNorm G (B - G) *
              ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖)) := by
              rw [hAngleEq]
      _ =
        ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
            (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ := by
            field_simp [hNormNe, hStepNe, div_eq_mul_inv]

/-- Helper for Chapter05 Lemma 5.4.19: the normalized weighted-stage defect ratio is exactly
the guarded DFP angle `dfpErrorAngle`. -/
theorem stageRatio_eq_dfpErrorAngle_local
    (G B : MatrixN) (s : Point) :
    let S : MatrixN := CFC.sqrt G
    let E : MatrixN := ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
    let u : Point := Matrix.toEuclideanLin S s
    ‖Matrix.toEuclideanLin E u‖ /
        (frobeniusDfpSqrtWeightedMatrixNorm G (B - G) * ‖u‖) = dfpErrorAngle G B s := by
  dsimp
  by_cases hden :
      frobeniusDfpSqrtWeightedMatrixNorm G (B - G) *
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ =
        0
  · -- On the guarded zero-denominator branch, both sides reduce to `0`.
    simp [dfpErrorAngle, hden]
  · -- Away from the guarded branch, the weighted-stage ratio is definitionally the active angle.
    simpa using
      (dfpErrorAngle_eq_weightedRatio_of_den_ne_local G B s hden).symm

/-- Helper for Chapter05 Lemma 5.4.19: the normalized DFP angle already lies in `[0, 1]`,
so later contraction estimates can use its positivity and upper bound without reopening the
guarded denominator in `dfpErrorAngle`. -/
lemma dfpErrorAngle_mem_Icc_local
    (A B : MatrixN) (s : Point) :
    dfpErrorAngle A B s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hden :
      frobeniusDfpSqrtWeightedMatrixNorm A (B - A) *
          ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖ =
        0
  · -- On the guarded zero-denominator branch, the normalized angle is definitionally `0`.
    simp [dfpErrorAngle, hden]
  · let E : MatrixN := (((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN)
    let u : Point := Matrix.toEuclideanLin (CFC.sqrt A) s
    have hden' : frobeniusDfpFrobeniusNorm E * ‖u‖ ≠ 0 := by
      -- Rewrite the guarded denominator into the standard normalized-angle denominator once.
      simpa [E, u, frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using hden
    have hAngleIcc :
        ‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖) ∈ Set.Icc (0 : ℝ) 1 := by
      -- The active branch is exactly the Frobenius-angle ratio from Lemma 5.4.17.
      simpa [frobeniusDfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc E u
    have hAngleEq :
        dfpErrorAngle A B s =
          ‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖) := by
      simpa [E, u, frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using
        (dfpErrorAngle_eq_weightedRatio_of_den_ne_local A B s hden)
    rw [hAngleEq]
    exact hAngleIcc

/-- Helper for Chapter05 Lemma 5.4.19: when the weighted defect matrix `E` is symmetric, the
transpose-side projector product is literally the transpose of the right-projector product. -/
theorem leftProjectedNorm_eq_rightProjectedNorm_of_symm_local
    {Q E : MatrixN}
    (hEsymm : E.IsSymm) :
    (Q.transpose * E).transpose = E * Q := by
  -- Move the transpose across the product and then use symmetry of `E`.
  simp [Matrix.transpose_mul, hEsymm.eq]

/-- Helper for Chapter05 Lemma 5.4.19: the transpose-side projected defect action is controlled
by the same right-projector Frobenius norm used in the mixed-rank-one bound from
Lemma 5.4.17. -/
theorem leftProjectedAction_norm_le_projectedCore_local
    {Q E : MatrixN} {u : Point}
    (hEsymm : E.IsSymm) :
    ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
      frobeniusDfpFrobeniusNorm (E * Q) * ‖u‖ := by
  have hMulVec :
      ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
        frobeniusDfpFrobeniusNorm (Q.transpose * E) * ‖u‖ := by
    -- First bound the transpose-side action by the Frobenius norm of its own matrix spelling.
    simpa [frobeniusDfpFrobeniusNorm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, l2Norm, lpNorm] using
      (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm
        (Q.transpose * E) u.ofLp)
  have hNormEq :
      frobeniusDfpFrobeniusNorm (Q.transpose * E) = frobeniusDfpFrobeniusNorm (E * Q) := by
    -- Then transport back to the stable right-projector spelling by transpose invariance.
    simpa [frobeniusDfpFrobeniusNorm, Matrix.transpose_mul, hEsymm.eq] using
      (Matrix.frobenius_norm_transpose (Q.transpose * E)).symm
  calc
    ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
        frobeniusDfpFrobeniusNorm (Q.transpose * E) * ‖u‖ := hMulVec
    _ = frobeniusDfpFrobeniusNorm (E * Q) * ‖u‖ := by rw [hNormEq]

/-- Helper for Chapter05 Lemma 5.4.19: in the weighted coordinates used for the local DFP step,
the transported Hessian `B̃` and defect matrix `E = B̃ - 1` are both symmetric. -/
theorem weightedStageSymmetry_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
    let E : MatrixN := Btilde - 1
    Btilde.IsSymm ∧ E.IsSymm := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the frozen square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
    -- Inversion preserves symmetry for this fixed square-root weight.
    simpa [hStrans] using Matrix.transpose_nonsing_inv S
  have hBsymm : (A.B k).IsSymm := by
    -- Every stored DFP Hessian approximation is symmetric because it is positive definite.
    simpa [Matrix.isHermitian_iff_isSymm] using (A.matrices_posDef k).isHermitian
  have hBtildeSymm : Btilde.IsSymm := by
    -- Conjugating by the symmetric inverse square root preserves symmetry.
    change (S⁻¹ * A.B k * S⁻¹).transpose = S⁻¹ * A.B k * S⁻¹
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hSinvTrans, hBsymm.eq]
  constructor
  · exact hBtildeSymm
  · -- Subtracting the symmetric identity keeps the weighted defect symmetric.
    change (Btilde - 1).transpose = Btilde - 1
    simp [Matrix.transpose_sub, hBtildeSymm.eq]

/-- Helper for Chapter05 Lemma 5.4.19: the Hessian-side Broyden direction is exactly the
projected weighted model residual `q^{-1/2} Qᵀ δ`. -/
theorem broydenClassHessianDirection_eq_projectedModelResidual_local
    (B : MatrixN) (u v : Point)
    (hρ : dotProduct u v ≠ 0)
    (hq : 0 < dotProduct u (Matrix.toEuclideanLin B u)) :
    let a : Point := Matrix.toEuclideanLin B u
    let δ : Point := v - a
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    broydenClassHessianDirection B u v =
      (Real.sqrt q)⁻¹ • Matrix.toEuclideanLin Q.transpose δ := by
  let a : Point := Matrix.toEuclideanLin B u
  let δ : Point := v - a
  let ρ : ℝ := dotProduct u v
  let q : ℝ := dotProduct u a
  let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
  change broydenClassHessianDirection B u v = (Real.sqrt q)⁻¹ • Matrix.toEuclideanLin Q.transpose δ
  have hq_pos : 0 < q := by
    simpa [a, q] using hq
  have hq_ne : q ≠ 0 := hq_pos.ne'
  have hρ_ne : ρ ≠ 0 := by
    simpa [ρ] using hρ
  have hsqrt_ne : Real.sqrt q ≠ 0 := by
    exact Real.sqrt_ne_zero'.2 hq_pos
  have hProjectorApply :
      Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • v - a := by
    -- Expand the transpose-side projector action once and collapse the scalar coefficients in the
    -- frozen `(a, δ, ρ, q, Q)` spelling.
    apply WithLp.ofLp_injective
    ext i
    simp [Q, δ, a, q, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec, dotProduct_sub]
    field_simp [hρ]
    ring
  have hInvSmul :
      Real.sqrt q • (q⁻¹ • a) = (Real.sqrt q)⁻¹ • a := by
    rw [smul_smul]
    congr 1
    field_simp [hq_ne, hsqrt_ne]
    nlinarith [Real.sq_sqrt (le_of_lt hq_pos)]
  have hProjectorSmul :
      (Real.sqrt q)⁻¹ • ((q * ρ⁻¹) • v) = Real.sqrt q • (ρ⁻¹ • v) := by
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hρ_ne, hq_ne, hsqrt_ne]
    nlinarith [Real.sq_sqrt (le_of_lt hq_pos)]
  -- Scale back by `sqrt q` once so the target matches the source projector spelling.
  calc
    broydenClassHessianDirection B u v = Real.sqrt q • (ρ⁻¹ • v - q⁻¹ • a) := by
      simp [broydenClassHessianDirection_eq, a, q, ρ]
    _ = Real.sqrt q • (ρ⁻¹ • v) - (Real.sqrt q)⁻¹ • a := by
          rw [smul_sub, hInvSmul]
    _ = (Real.sqrt q)⁻¹ • ((q * ρ⁻¹) • v) - (Real.sqrt q)⁻¹ • a := by
          rw [hProjectorSmul]
    _ = (Real.sqrt q)⁻¹ • ((q * ρ⁻¹) • v - a) := by
          rw [smul_sub]
    _ = (Real.sqrt q)⁻¹ • Matrix.toEuclideanLin Q.transpose δ := by
          rw [hProjectorApply]

/-- Helper for Chapter05 Lemma 5.4.19: the exact dual-minus-BFGS correction is the rank-one
matrix built from the projected model residual `Qᵀ δ`. -/
theorem dfpDualMinusBfgs_eq_projectedCorrection_local
    (B : MatrixN) (hB : Matrix.IsSymm B) (u v : Point)
    (hρ : dotProduct u v ≠ 0)
    (hq : 0 < dotProduct u (Matrix.toEuclideanLin B u)) :
    let a : Point := Matrix.toEuclideanLin B u
    let δ : Point := v - a
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v =
      q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin Q.transpose δ) (Matrix.toEuclideanLin Q.transpose δ) := by
  let a : Point := Matrix.toEuclideanLin B u
  let δ : Point := v - a
  let ρ : ℝ := dotProduct u v
  let q : ℝ := dotProduct u a
  let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
  change
    dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v =
      q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin Q.transpose δ) (Matrix.toEuclideanLin Q.transpose δ)
  have hqMulVec : 0 < dotProduct u (B.mulVec u) := by
    -- Rewrite the quadratic denominator to the raw `mulVec` spelling expected by the owner
    -- Broyden-class bridge.
    simpa [a, q, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hq
  have hDirection :
      broydenClassHessianDirection B u v =
        (Real.sqrt q)⁻¹ • Matrix.toEuclideanLin Q.transpose δ := by
      -- Keep the correction vector in the exact frozen `Qᵀ δ` coordinates before taking the
      -- outer product.
    simpa [a, δ, ρ, q, Q] using
      broydenClassHessianDirection_eq_projectedModelResidual_local B u v hρ hq
  have hsqrt_ne : Real.sqrt q ≠ 0 := Real.sqrt_ne_zero'.2 hq
  let w : Point := Matrix.toEuclideanLin Q.transpose δ
  let c : ℝ := (Real.sqrt q)⁻¹
  have hScale :
      Matrix.vecMulVec (c • w) (c • w) = (c * c) • Matrix.vecMulVec w w := by
    -- Pull the scalar factors out of the rank-one matrix using the dedicated outer-product API.
    calc
      Matrix.vecMulVec (c • w) (c • w) = c • Matrix.vecMulVec w (c • w) := by
            simp
      _ = c • (c • Matrix.vecMulVec w w) := by
            simp
      _ = (c * c) • Matrix.vecMulVec w w := by
            simp [smul_smul, mul_assoc]
  calc
    dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v
        =
      Matrix.vecMulVec
        (broydenClassHessianDirection B u v)
        (broydenClassHessianDirection B u v) := by
          -- Rewrite the dual update through the exact Broyden-direction correction and cancel the
          -- common BFGS base term.
          rw [dfpDualHessianUpdate_eq_bfgsHessianUpdate_add_hessianDirection B hB u v hρ hqMulVec]
          abel_nf
    _ =
      Matrix.vecMulVec (c • w) (c • w) := by
          rw [hDirection]
    _ =
      (c * c) • Matrix.vecMulVec w w := by
          rw [hScale]
    _ =
      q⁻¹ • Matrix.vecMulVec w w := by
          have hc_sq : c * c = q⁻¹ := by
            -- The duplicated `q^{-1/2}` factor is exactly `q⁻¹`.
            calc
              c * c = (Real.sqrt q)⁻¹ * (Real.sqrt q)⁻¹ := by
                        rfl
              _ = (Real.sqrt q)⁻¹ ^ (2 : ℕ) := by
                    simp [pow_two]
              _ = ((Real.sqrt q) ^ (2 : ℕ))⁻¹ := by
                    rw [inv_pow]
              _ = q⁻¹ := by
                    rw [pow_two]
                    congr 1
                    nlinarith [Real.sq_sqrt (le_of_lt hq)]
          rw [hc_sq]

/-- Helper for Chapter05 Lemma 5.4.19: once the residual coefficient `c` is at most `1 / 2`
and the projector coefficient `a` lies in `[3 / 8, 1]`, the double-application scalar factor
`(1 + c) (sqrt(1 - a θ²) + c)` is absorbed by the source-style
`sqrt(1 - (3 / 8) θ²) + (5 / 2) c` bound. -/
theorem projectorScalarAbsorb_local
    {a c θ2 : ℝ}
    (hc_nonneg : 0 ≤ c)
    (hc_half : c ≤ 1 / 2)
    (ha : a ∈ Set.Icc (3 / 8 : ℝ) 1)
    (hθ2 : θ2 ∈ Set.Icc (0 : ℝ) 1) :
    (1 + c) * (Real.sqrt (1 - a * θ2) + c) ≤
      Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + (5 / 2 : ℝ) * c := by
  rcases ha with ⟨ha_low, ha_high⟩
  rcases hθ2 with ⟨hθ2_nonneg, hθ2_le_one⟩
  have hsqrt_arg_nonneg : 0 ≤ 1 - a * θ2 := by
    nlinarith
  have hsqrt_arg_le_ref : 1 - a * θ2 ≤ 1 - (3 / 8 : ℝ) * θ2 := by
    nlinarith
  have hsqrt_le_ref :
      Real.sqrt (1 - a * θ2) ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θ2) := by
    -- Monotonicity of `sqrt` handles the downgrade from `a` to the uniform lower bound `3 / 8`.
    exact Real.sqrt_le_sqrt hsqrt_arg_le_ref
  have hsqrt_le_one : Real.sqrt (1 - a * θ2) ≤ 1 := by
    -- The square-root term is bounded by `1` because its argument lies in `[0, 1]`.
    refine (Real.sqrt_le_iff).2 ?_
    constructor
    · positivity
    · nlinarith
  have hcsqrt_le : c * Real.sqrt (1 - a * θ2) ≤ c := by
    -- The residual correction gains one factor `c` and the remaining square-root is at most `1`.
    calc
      c * Real.sqrt (1 - a * θ2) ≤ c * 1 := by
        exact mul_le_mul_of_nonneg_left hsqrt_le_one hc_nonneg
      _ = c := by ring
  have hc_sq_le : c ^ (2 : ℕ) ≤ c / 2 := by
    -- The assumption `c ≤ 1 / 2` makes the quadratic correction harmless.
    have hmul : c * c ≤ c * (1 / 2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hc_half hc_nonneg
    nlinarith
  calc
    (1 + c) * (Real.sqrt (1 - a * θ2) + c)
        = Real.sqrt (1 - a * θ2) + c * Real.sqrt (1 - a * θ2) + c + c ^ (2 : ℕ) := by
            ring
    _ ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + c + c + c ^ (2 : ℕ) := by
          nlinarith
    _ ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + c + c + c / 2 := by
          nlinarith
    _ = Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + (5 / 2 : ℝ) * c := by
          ring

/-- Helper for Chapter05 Lemma 5.4.19: the weighted secant residual bound
`‖v - u‖ ≤ βₖ ‖u‖` with `βₖ ∈ [0, 1 / 3]` already yields the lower curvature estimate,
nonvanishing secant denominator, and the coarse upper norm bound on `v`. -/
theorem weightedSecantCurvatureBounds_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0) :
    (1 - βk) * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u v ∧
      dotProduct v u ≠ 0 ∧
      ‖v‖ ≤ (1 + βk) * ‖u‖ := by
  have hOneSymm : (1 : MatrixN).IsSymm := by
    simp [Matrix.IsSymm]
  have hOneDet : IsUnit ((1 : MatrixN).det) := by
    simpa using (isUnit_one : IsUnit (1 : ℝ))
  have hβk_lt_one : βk < 1 := by
    nlinarith [hβk.2]
  have hcurvBounds :=
    curvaturePairing_bounds_of_inverseSecantResidual_le
      (1 : MatrixN)
      hOneSymm
      hOneDet
      βk
      u
      v
      (by simpa using hres)
  have hcurvNe :
      dotProduct v u ≠ 0 := by
    -- The identity specialization of Lemma 5.4.17 already keeps the secant denominator away
    -- from zero under the weighted residual hypothesis.
    simpa [dotProduct_comm] using
      curvaturePairing_ne_zero_of_inverseSecantResidual_le
        (1 : MatrixN)
        hOneSymm
        hOneDet
        βk
        hβk_lt_one
        u
        v
        (by simpa using hres)
        (by simpa using hu)
  have hvNorm :
      ‖v‖ ≤ (1 + βk) * ‖u‖ := by
    have hvAdd :
        ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le (v - u) u)
    -- Split `v` into the residual part and the model step, then use the residual hypothesis.
    calc
      ‖v‖ ≤ ‖v - u‖ + ‖u‖ := hvAdd
      _ ≤ βk * ‖u‖ + ‖u‖ := by
            gcongr
      _ = (1 + βk) * ‖u‖ := by
            ring
  exact ⟨by simpa using hcurvBounds.1, hcurvNe, hvNorm⟩

/-- Helper for Chapter05 Lemma 5.4.19: after dividing the weighted residual estimate by the
positive step norm, the scalar correction coefficient from Lemma 5.4.17 is at most `1 / 2`. -/
theorem weightedResidualCoefficient_le_half_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0) :
    (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ 1 / 2 := by
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1mb_pos : 0 < 1 - βk := by
    nlinarith [hβk.2]
  have hresDiv : ‖v - u‖ / ‖u‖ ≤ βk := by
    exact (div_le_iff₀ hu_norm_pos).2 hres
  have hscale : (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (1 - βk)⁻¹ * βk := by
    gcongr
  have hhalf : (1 - βk)⁻¹ * βk ≤ (1 / 2 : ℝ) := by
    have hmain : βk / (1 - βk) ≤ (1 / 2 : ℝ) := by
      refine (div_le_iff₀ h1mb_pos).2 ?_
      nlinarith [hβk.2]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmain
  exact hscale.trans hhalf

/-

/-- Helper for Chapter05 Lemma 5.4.19: the two-sided projector block `Qᵀ * E * Q` inherits the
source `sqrt(1 - (3 / 8) θ²)` contraction surface with the doubled residual coefficient
`(5 / 2) c`, where `c = (1 - βₖ)⁻¹ * ‖v - u‖ / ‖u‖`. -/
theorem weightedProjectorAssembly_le_local
    {βk : ℝ} {u v : Point} {E : MatrixN}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0)
    (hEsymm : E.IsSymm) :
    let ρ : ℝ := dotProduct v u
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    let c : ℝ := (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖)
    frobeniusDfpFrobeniusNorm (Q.transpose * E * Q) ≤
      (Real.sqrt
          (1 - (3 / 8 : ℝ) *
            (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
        (5 / 2 : ℝ) * c) * frobeniusDfpFrobeniusNorm E := by
  dsimp
  let _ := Matrix.frobeniusNormedAddCommGroup (Fin n) (Fin n) ℝ
  set ρ : ℝ := dotProduct v u
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
  set c : ℝ := (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖)
  have hOneSymm : (1 : MatrixN).IsSymm := by
    simp [Matrix.IsSymm]
  have hOneDet : IsUnit ((1 : MatrixN).det) := by
    simpa using (isUnit_one : IsUnit (1 : ℝ))
  have hc_nonneg : 0 ≤ c := by
    -- The residual coefficient is nonnegative because both the inverse curvature factor and the
    -- normalized residual are nonnegative.
    have h1mb_pos : 0 < 1 - βk := by
      nlinarith [hβk.2]
    have hdiv_nonneg : 0 ≤ ‖v - u‖ / ‖u‖ := by
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
    exact mul_nonneg (inv_nonneg.mpr h1mb_pos.le) hdiv_nonneg
  have hc_half : c ≤ 1 / 2 := by
    -- The one-third secant range keeps the scalar residual coefficient below one half.
    simpa [c, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      weightedResidualCoefficient_le_half_local hβk hres hu
  have hαIcc :
      ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) ∈ Set.Icc (3 / 8 : ℝ) 1 := by
    simpa [pow_two] using residualControlAlpha_formula_mem_Icc βk hβk
  have hThetaIcc :
      (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [frobeniusDfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc E u
  have hThetaSqIcc :
      (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hThetaIcc with ⟨hTheta_nonneg, hTheta_le_one⟩
    constructor
    · positivity
    · nlinarith
  have hRightProjector :
      frobeniusDfpFrobeniusNorm (E * Q) ≤
        (Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          c) * frobeniusDfpFrobeniusNorm E := by
    -- First apply the one-sided mixed-rank-one estimate to the right projector `Q`.
    have hRightProjectorRaw :
        ‖E * Q‖_F ≤
          (Real.sqrt
              (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                (‖Matrix.toEuclideanLin E u‖ / (‖E‖_F * ‖u‖)) ^ (2 : ℕ)) +
            c) * ‖E‖_F := by
      simpa [Q, ρ, c, dotProduct_comm, norm_sub_rev] using
        frobenius_rightMul_mixedRankOne_le
          (1 : MatrixN)
          hOneSymm
          hOneDet
          βk
          hβk
          u
          v
          (by simpa using hres)
          (by simpa using hu)
          E
    simpa [frobeniusDfpFrobeniusNorm] using hRightProjectorRaw
  have hRightDowngraded :
      frobeniusDfpFrobeniusNorm (E * Q) ≤
        (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          c) * frobeniusDfpFrobeniusNorm E := by
    have hSqrtLe :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) ≤
          Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) := by
      -- Lowering the projector coefficient from `α(βk)` to the uniform `3 / 8` weakens the
      -- contraction surface but keeps the statement source-facing.
      apply Real.sqrt_le_sqrt
      nlinarith [hαIcc.1, hThetaSqIcc.1, hThetaSqIcc.2]
    have hAdd :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c ≤
          Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c := by
      linarith
    exact hRightProjector.trans <|
      mul_le_mul_of_nonneg_right hAdd (by simpa [frobeniusDfpFrobeniusNorm] using norm_nonneg E)
  have hLeftNormEq :
      frobeniusDfpFrobeniusNorm (Q.transpose * E) = frobeniusDfpFrobeniusNorm (E * Q) := by
    -- Symmetry of `E` turns the transpose-side spelling into the same right-projector norm.
    simpa [frobeniusDfpFrobeniusNorm, Matrix.transpose_mul, hEsymm.eq] using
      (Matrix.frobenius_norm_transpose (Q.transpose * E)).symm
  have hLeftProjector :
      frobeniusDfpFrobeniusNorm (Q.transpose * E * Q) ≤
        (Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                  (frobeniusDfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) +
          c) * frobeniusDfpFrobeniusNorm (Q.transpose * E) := by
    -- Apply the same one-sided estimate once more to the already projected matrix `Qᵀ * E`.
    have hLeftProjectorRaw :
        ‖Q.transpose * E * Q‖_F ≤
          (Real.sqrt
              (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                    (‖Q.transpose * E‖_F * ‖u‖)) ^ (2 : ℕ)) +
            c) * ‖Q.transpose * E‖_F := by
      simpa [Q, ρ, c, dotProduct_comm, norm_sub_rev, Matrix.mul_assoc] using
        frobenius_rightMul_mixedRankOne_le
          (1 : MatrixN)
          hOneSymm
          hOneDet
          βk
          hβk
          u
          v
          (by simpa using hres)
          (by simpa using hu)
          (Q.transpose * E)
    simpa [frobeniusDfpFrobeniusNorm] using hLeftProjectorRaw
  have hProjectedThetaIcc :
      (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
          (frobeniusDfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [frobeniusDfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc (Q.transpose * E) u
  have hLeftCoarse :
      frobeniusDfpFrobeniusNorm (Q.transpose * E * Q) ≤
        (1 + c) * frobeniusDfpFrobeniusNorm (Q.transpose * E) := by
    have hSqrtLeOne :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                  (frobeniusDfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) ≤
          1 := by
      refine (Real.sqrt_le_iff).2 ?_
      constructor
      · positivity
      · nlinarith [hαIcc.1, hProjectedThetaIcc.1, hProjectedThetaIcc.2]
    have hAdd :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                  (frobeniusDfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) +
            c ≤
          1 + c := by
      linarith
    exact hLeftProjector.trans <|
      mul_le_mul_of_nonneg_right hAdd
        (by simpa [frobeniusDfpFrobeniusNorm] using norm_nonneg (Q.transpose * E))
  have hThreeEighths : (3 / 8 : ℝ) ∈ Set.Icc (3 / 8 : ℝ) 1 := by
    constructor <;> norm_num
  have hAbsorb :
      (1 + c) *
          (Real.sqrt
              (1 - (3 / 8 : ℝ) *
                (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c) ≤
        Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * c := by
    -- Absorb the second projector application into the same source `sqrt(1 - (3 / 8) θ²)`
    -- surface with a doubled residual coefficient.
    exact projectorScalarAbsorb_local hc_nonneg hc_half hThreeEighths hThetaSqIcc
  calc
    frobeniusDfpFrobeniusNorm (Q.transpose * E * Q) ≤ (1 + c) * frobeniusDfpFrobeniusNorm (Q.transpose * E) :=
      hLeftCoarse
    _ = (1 + c) * frobeniusDfpFrobeniusNorm (E * Q) := by rw [hLeftNormEq]
    _ ≤ (1 + c) *
          ((Real.sqrt
              (1 - (3 / 8 : ℝ) *
                (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c) * frobeniusDfpFrobeniusNorm E) := by
            gcongr
    _ =
        ((1 + c) *
            (Real.sqrt
                (1 - (3 / 8 : ℝ) *
                  (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
              c)) *
          frobeniusDfpFrobeniusNorm E := by
            ring
    _ ≤
        (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (frobeniusDfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * c) * frobeniusDfpFrobeniusNorm E := by
            exact mul_le_mul_of_nonneg_right hAbsorb
              (by simpa [frobeniusDfpFrobeniusNorm] using norm_nonneg E)

-/

/-- Helper for Chapter05 Lemma 5.4.19: on the one-third secant range, the same residual
coefficient is in fact `O(βₖ)`, so later projector-error terms can be absorbed into a
`βₖ * ‖E‖` contribution. -/
theorem weightedResidualCoefficient_le_threeHalves_mul_beta_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0) :
    (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (3 / 2 : ℝ) * βk := by
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1mb_pos : 0 < 1 - βk := by
    nlinarith [hβk.2]
  have hresDiv : ‖v - u‖ / ‖u‖ ≤ βk := by
    exact (div_le_iff₀ hu_norm_pos).2 hres
  have hscale : (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (1 - βk)⁻¹ * βk := by
    gcongr
  have hmain : (1 - βk)⁻¹ * βk ≤ (3 / 2 : ℝ) * βk := by
    have hbound : βk / (1 - βk) ≤ (3 / 2 : ℝ) * βk := by
      refine (div_le_iff₀ h1mb_pos).2 ?_
      nlinarith [hβk.1, hβk.2]
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound
  exact hscale.trans hmain

/-- Helper for Chapter05 Lemma 5.4.19: in the frozen weighted coordinates, the mixed-rank-one
projector piece of the next BFGS defect already satisfies the source `sqrt(1 - (3 / 8) θ²)`
contraction up to the linear residual coefficient `(3 / 2) βk`. -/
theorem weightedStageProjectorCoreBound_local
    {βk : ℝ} {Btilde : MatrixN} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0) :
    let E : MatrixN := Btilde - 1
    let Q : MatrixN := 1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde
    frobeniusDfpFrobeniusNorm (E * Q) ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (3 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E := by
  dsimp
  set E : MatrixN := Btilde - 1
  set Q : MatrixN := 1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hOneSymm : (1 : MatrixN).IsSymm := by
    simp [Matrix.IsSymm]
  have hOneDet : IsUnit ((1 : MatrixN).det) := by
    simpa using (isUnit_one : IsUnit (1 : ℝ))
  have hCoreRaw :=
    frobenius_rightMul_mixedRankOne_le
      (M := (1 : MatrixN))
      hOneSymm
      hOneDet
      βk
      hβk
      sTilde
      yTilde
      (by simpa using hres)
      (by simpa using hsTilde)
      E
  have hCoeff :
      (1 - βk)⁻¹ * ‖yTilde - sTilde‖ / ‖sTilde‖ ≤ (3 / 2 : ℝ) * βk := by
    -- Convert the scalar residual correction directly into the local one-third coefficient `βk`.
    simpa [norm_sub_rev, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      weightedResidualCoefficient_le_threeHalves_mul_beta_local hβk hres hsTilde
  have hAngleIcc : dfpErrorAngle (1 : MatrixN) Btilde sTilde ∈ Set.Icc (0 : ℝ) 1 := by
    -- Keep the normalized angle in `[0,1]` before lifting the projector coefficient to `3 / 8`.
    simpa using dfpErrorAngle_mem_Icc_local (1 : MatrixN) Btilde sTilde
  rcases hAngleIcc with ⟨hAngle_nonneg, hAngle_le_one⟩
  by_cases hEnorm : frobeniusDfpFrobeniusNorm E = 0
  · -- If the current weighted defect vanishes, then the projector piece vanishes as well.
    have hEzero : E = 0 := by
      let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
      simpa [frobeniusDfpFrobeniusNorm] using hEnorm
    simp [E, Q, hEzero, frobeniusDfpFrobeniusNorm]
  · have hsNorm_pos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
    have hsNorm_ne : ‖sTilde‖ ≠ 0 := hsNorm_pos.ne'
    have hEnorm_ne : frobeniusDfpFrobeniusNorm E ≠ 0 := hEnorm
    have hCurrentNorm :
        frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) = frobeniusDfpFrobeniusNorm E := by
      -- At the identity weight, the weighted defect norm is exactly `‖E‖_F`.
      simpa [E, frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm]
    have hAngleMul :
        frobeniusDfpFrobeniusNorm E * dfpErrorAngle (1 : MatrixN) Btilde sTilde =
          ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
      -- Specialize the weighted-angle identity at `A = 1` so the frozen defect is `E = B̃ - 1`.
      calc
        frobeniusDfpFrobeniusNorm E * dfpErrorAngle (1 : MatrixN) Btilde sTilde
            = frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) *
                dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
                  rw [hCurrentNorm]
        _ = ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
              simpa [E] using
                (weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
                  (G := (1 : MatrixN))
                  (B := Btilde)
                  (s := sTilde))
    have hAngleEq :
        ‖Matrix.toEuclideanLin E sTilde‖ / (frobeniusDfpFrobeniusNorm E * ‖sTilde‖) =
          dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
      -- Divide the angle identity by the nonzero Frobenius norm once.
      apply mul_right_cancel₀ hEnorm_ne
      calc
        (‖Matrix.toEuclideanLin E sTilde‖ / (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) *
              frobeniusDfpFrobeniusNorm E
            = ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
                field_simp [hEnorm_ne, hsNorm_ne, mul_comm, mul_left_comm, mul_assoc]
        _ = frobeniusDfpFrobeniusNorm E * dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
              rw [hAngleMul]
        _ = dfpErrorAngle (1 : MatrixN) Btilde sTilde * frobeniusDfpFrobeniusNorm E := by
              ring
    have hAlpha :
        ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) ∈ Set.Icc (3 / 8 : ℝ) 1 := by
      simpa [pow_two] using residualControlAlpha_formula_mem_Icc βk hβk
    have hSqrtLe :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E sTilde‖ / (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) ≤
          Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) := by
      -- The coefficient from Lemma 5.4.17 is uniformly at least `3 / 8`.
      apply Real.sqrt_le_sqrt
      rw [hAngleEq]
      nlinarith [hAlpha.1, hAngle_nonneg, hAngle_le_one]
    have hMainCore :
        frobeniusDfpFrobeniusNorm (E * Q) ≤
          (Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (1 - βk)⁻¹ * ‖yTilde - sTilde‖ / ‖sTilde‖) * frobeniusDfpFrobeniusNorm E := by
      -- Rewrite Lemma 5.4.17 directly into the local `frobeniusDfpFrobeniusNorm` spelling.
      simpa [E, Q, frobeniusDfpFrobeniusNorm, norm_sub_rev, dotProduct_comm] using hCoreRaw
    have hMain :
        frobeniusDfpFrobeniusNorm (E * Q) ≤
          (Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E := by
      have hAdd :
          Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (1 - βk)⁻¹ * ‖yTilde - sTilde‖ / ‖sTilde‖ ≤
            Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk := by
        linarith
      exact hMainCore.trans <|
        mul_le_mul_of_nonneg_right hAdd (by
          simpa [frobeniusDfpFrobeniusNorm] using (norm_nonneg E))
    have hLift :
        (Real.sqrt
              (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                (‖Matrix.toEuclideanLin E sTilde‖ /
                    (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
            (3 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E ≤
          (Real.sqrt
                (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E := by
      have hSumLe :
          Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk ≤
            Real.sqrt
                (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk := by
        linarith
      exact mul_le_mul_of_nonneg_right hSumLe (norm_nonneg _)
    calc
      frobeniusDfpFrobeniusNorm (E * Q) ≤
          (Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E := hMain
      _ ≤
          (Real.sqrt
                (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E := by
                exact hLift

/-- Helper for Chapter05 Lemma 5.4.19: the rank-one matrix `u vᵀ` has operator norm at most
`‖u‖ ‖v‖`. -/
lemma vecMulVec_opNorm_le_mul_local
    (u v : Point) :
    ‖Matrix.vecMulVec u v‖ ≤ ‖u‖ * ‖v‖ := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Matrix.vecMulVec u v))
  have hbound :
      ∀ z : Point, ‖T z‖ ≤ (‖u‖ * ‖v‖) * ‖z‖ := by
    intro z
    have hTz : T z = dotProduct z v • u := by
      change Matrix.toEuclideanLin (Matrix.vecMulVec u v) z = dotProduct z v • u
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp [Matrix.vecMulVec_mulVec, dotProduct_comm]
    -- Evaluate the rank-one map on `z`, then apply Cauchy-Schwarz to the scalar coefficient.
    calc
      ‖T z‖ = ‖dotProduct z v • u‖ := by
            rw [hTz]
      _ = ‖dotProduct z v‖ * ‖u‖ := by
            rw [norm_smul]
      _ ≤ (‖z‖ * ‖v‖) * ‖u‖ := by
            gcongr
            simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
              mul_comm] using
              (abs_real_inner_le_norm z v)
      _ = (‖u‖ * ‖v‖) * ‖z‖ := by
            ring
  have hOpNorm :
      ‖T‖ ≤ ‖u‖ * ‖v‖ := by
    exact ContinuousLinearMap.opNorm_le_bound T (mul_nonneg (norm_nonneg u) (norm_nonneg v))
      hbound
  calc
    ‖Matrix.vecMulVec u v‖ = ‖T‖ := by
          simpa [T] using (Matrix.l2_opNorm_toEuclideanCLM (Matrix.vecMulVec u v)).symm
    _ ≤ ‖u‖ * ‖v‖ := hOpNorm

/-- Helper for Chapter05 Lemma 5.4.19: the rank-one matrix `w wᵀ` has operator norm at most
`‖w‖²`. -/
lemma vecMulVec_opNorm_le_sq_local
    (w : Point) :
    ‖Matrix.vecMulVec w w‖ ≤ ‖w‖ ^ (2 : ℕ) := by
  simpa [pow_two] using vecMulVec_opNorm_le_mul_local w w

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius norm of a rank-one matrix is bounded by
the product of the two vector norms. -/
lemma vecMulVec_frobeniusNorm_le_mul_local
    (u v : Point) :
    frobeniusDfpFrobeniusNorm (Matrix.vecMulVec u v) ≤ ‖u‖ * ‖v‖ := by
  exact le_of_eq <| by
    simpa [frobeniusDfpFrobeniusNorm] using frobenius_norm_vecMulVec_eq u v

/-- Helper for Chapter05 Lemma 5.4.19: the additive rank-one residual bucket from the weighted
BFGS stage is already `O(βₖ)` under the one-third secant bound. -/
theorem weightedResidualBucket_le_beta_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0)
    (hcurv : 0 < dotProduct u v) :
    ‖(dotProduct u v)⁻¹ • Matrix.vecMulVec (v - u) (v - u)‖ ≤ βk := by
  let r : Point := v - u
  have hcurvLower :
      (1 - βk) * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u v := by
    exact (weightedSecantCurvatureBounds_local hβk hres hu).1
  have hrSq :
      ‖r‖ ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) := by
    -- Square the residual estimate once so the rank-one Frobenius norm becomes algebraic.
    have hrNonneg : 0 ≤ ‖r‖ := norm_nonneg _
    have hβuNonneg : 0 ≤ βk * ‖u‖ := mul_nonneg hβk.1 (norm_nonneg _)
    have : ‖r‖ * ‖r‖ ≤ (βk * ‖u‖) * (βk * ‖u‖) := by
      exact mul_le_mul hres hres hrNonneg hβuNonneg
    simpa [r, pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  have hrSqLeBetaCurv :
      ‖r‖ ^ (2 : ℕ) ≤ βk * dotProduct u v := by
    have hβmul :
        βk ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) ≤ βk * ((1 - βk) * ‖u‖ ^ (2 : ℕ)) := by
      have hcoef : βk ^ (2 : ℕ) ≤ βk * (1 - βk) := by
        nlinarith [hβk.1, hβk.2]
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg u) 2)
    calc
      ‖r‖ ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) := hrSq
      _ ≤ βk * ((1 - βk) * ‖u‖ ^ (2 : ℕ)) := hβmul
      _ ≤ βk * dotProduct u v := by
            have hβk_nonneg : 0 ≤ βk := hβk.1
            gcongr
  -- Convert the Frobenius norm of the rank-one residual to the scalar quotient and divide by the
  -- positive secant curvature only once at the end.
  let ρ : ℝ := dotProduct u v
  have hScaledRankOne :
      ρ⁻¹ • Matrix.vecMulVec r r = Matrix.vecMulVec ((ρ⁻¹ : ℝ) • r) r := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  have hScaledBound :
      ‖ρ⁻¹ • Matrix.vecMulVec r r‖ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖r‖ := by
    rw [hScaledRankOne]
    exact vecMulVec_opNorm_le_mul_local ((ρ⁻¹ : ℝ) • r) r
  calc
    ‖ρ⁻¹ • Matrix.vecMulVec r r‖ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖r‖ := hScaledBound
    _ = |ρ|⁻¹ * ‖r‖ ^ (2 : ℕ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring
    _ = ‖r‖ ^ (2 : ℕ) / dotProduct u v := by
          rw [show ρ = dotProduct u v by rfl, abs_of_pos hcurv]
          field_simp [hcurv.ne']
    _ ≤ βk := by
          exact (div_le_iff₀ hcurv).2 hrSqLeBetaCurv

/-- Helper for Chapter05 Lemma 5.4.19: the weighted model residual `δ = ỹ - B̃ s̃` is exactly
the secant residual minus the current weighted defect action. -/
lemma weightedModelResidual_eq_secantResidual_sub_errorApply_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    δ = (yTilde - sTilde) - Matrix.toEuclideanLin E sTilde := by
  dsimp
  -- Rewrite `B̃ s̃` as `(1 + E) s̃` once so the secant residual and defect action separate.
  calc
    yTilde - Matrix.toEuclideanLin Btilde sTilde
        = yTilde - Matrix.toEuclideanLin ((Btilde - 1) + 1) sTilde := by simp
    _ = yTilde -
          (Matrix.toEuclideanLin (Btilde - 1) sTilde + Matrix.toEuclideanLin 1 sTilde) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec]
    _ = (yTilde - sTilde) - Matrix.toEuclideanLin (Btilde - 1) sTilde := by
          simp

/-- Helper for Chapter05 Lemma 5.4.19: pushing the projector `Qᵀ` through the weighted model
residual exposes the secant residual and the current defect action as separate terms before any
rank-one norm estimate is taken. -/
lemma projectedModelResidual_through_projector_split_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    Matrix.toEuclideanLin Q.transpose δ =
      Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
        Matrix.toEuclideanLin (Q.transpose * E) sTilde := by
  dsimp
  set E : MatrixN := Btilde - 1
  set ρ : ℝ := dotProduct sTilde yTilde
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  -- Route correction: split `δ` before any rank-one norm estimate so the secant residual remains
  -- visible in the later correction bundle.
  rw [show yTilde - Matrix.toEuclideanLin Btilde sTilde =
      (yTilde - sTilde) - Matrix.toEuclideanLin E sTilde by
        simpa [E] using
          weightedModelResidual_eq_secantResidual_sub_errorApply_local Btilde sTilde yTilde]
  rw [LinearMap.map_sub, toEuclideanLin_mul_apply]
  -- Now use linearity of `Qᵀ` once to separate the residual and defect-action contributions.

/-- Helper for Chapter05 Lemma 5.4.19: the explicit secant-residual cross bucket
`ρ⁻¹ (ỹ - s̃) ỹᵀ` is already `O(βₖ)` once the one-third curvature lower bound and the coarse
size estimate for `ỹ` are available. -/
theorem weightedResidualCrossBucketBound_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hcurv : 0 < dotProduct sTilde yTilde) :
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ ≤ 2 * βk := by
  let r : Point := yTilde - sTilde
  let ρ : ℝ := dotProduct sTilde yTilde
  rcases weightedSecantCurvatureBounds_local hβk hres hsTilde with
    ⟨hcurvLower, _hρne, hyNorm⟩
  have hrBound : ‖r‖ ≤ βk * ‖sTilde‖ := by
    simpa [r] using hres
  have hScaledRankOne :
      ρ⁻¹ • Matrix.vecMulVec r yTilde = Matrix.vecMulVec ((ρ⁻¹ : ℝ) • r) yTilde := by
    ext i j
    simp [r, ρ, Matrix.vecMulVec_apply, mul_assoc]
  have hRaw :
      ‖ρ⁻¹ • Matrix.vecMulVec r yTilde‖ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖yTilde‖ := by
    rw [hScaledRankOne]
    exact vecMulVec_opNorm_le_mul_local ((ρ⁻¹ : ℝ) • r) yTilde
  have hNormSqNonneg : 0 ≤ ‖sTilde‖ ^ (2 : ℕ) := by
    positivity
  have hProdLeCurv :
      ‖r‖ * ‖yTilde‖ ≤ (2 * βk) * dotProduct sTilde yTilde := by
    have hStepPair :
        ‖r‖ * ‖yTilde‖ ≤ (βk * (1 + βk)) * ‖sTilde‖ ^ (2 : ℕ) := by
      have hmul :
          ‖r‖ * ‖yTilde‖ ≤ (βk * ‖sTilde‖) * ((1 + βk) * ‖sTilde‖) := by
        exact mul_le_mul hrBound hyNorm (norm_nonneg _) (mul_nonneg hβk.1 (norm_nonneg _))
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hCoef :
        βk * (1 + βk) ≤ (2 * βk) * (1 - βk) := by
      nlinarith [hβk.1, hβk.2]
    calc
      ‖r‖ * ‖yTilde‖ ≤ (βk * (1 + βk)) * ‖sTilde‖ ^ (2 : ℕ) := hStepPair
      _ ≤ ((2 * βk) * (1 - βk)) * ‖sTilde‖ ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hCoef hNormSqNonneg
      _ = (2 * βk) * ((1 - βk) * ‖sTilde‖ ^ (2 : ℕ)) := by ring
      _ ≤ (2 * βk) * dotProduct sTilde yTilde := by
            have hβ_nonneg : 0 ≤ 2 * βk := by nlinarith [hβk.1]
            gcongr
  -- Divide by the positive curvature denominator only after all residual-size bounds have been
  -- collected in the numerator.
  calc
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖
        = ‖ρ⁻¹ • Matrix.vecMulVec r yTilde‖ := by
            simp [r, ρ]
    _ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖yTilde‖ := hRaw
    _ = |ρ|⁻¹ * (‖r‖ * ‖yTilde‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring
    _ = (‖r‖ * ‖yTilde‖) / dotProduct sTilde yTilde := by
          rw [show ρ = dotProduct sTilde yTilde by rfl, abs_of_pos hcurv]
          field_simp [hcurv.ne']
    _ ≤ 2 * βk := by
          exact (div_le_iff₀ hcurv).2 hProdLeCurv

/-- Helper for Chapter05 Lemma 5.4.19: replacing the local weighted residual coefficient
`βk = ‖S⁻¹‖² * h.γ * σk` by the fixed multiplier `c = ‖S⁻¹‖² * h.γ + 1` produces the positive
witnesses used in the published existential statement. -/
theorem betaBoundBySigmaMultiplier_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
    let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
    let c : ℝ := c0 + 1
    let σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    let βk : ℝ := c0 * σk
    βk ≤ c * σk ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
  dsimp
  have hc0_nonneg : 0 ≤ ‖(CFC.sqrt (frobeniusDfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ := by
    exact mul_nonneg (by positivity) h.gamma_nonneg
  have hσ_nonneg : 0 ≤ frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
    dsimp [frobeniusDfpSigma]
    positivity
  have hc_pos : 0 < ‖(CFC.sqrt (frobeniusDfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ + 1 := by
    linarith
  have hc0_le_c :
      ‖(CFC.sqrt (frobeniusDfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤
        ‖(CFC.sqrt (frobeniusDfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ + 1 := by
    linarith
  refine ⟨?_, hc_pos, ?_⟩
  · -- The enlarged multiplier `c = c0 + 1` dominates the exact local coefficient `c0`.
    exact mul_le_mul_of_nonneg_right hc0_le_c hσ_nonneg
  · -- Positivity of `c` immediately gives positivity of `(5 / 2) * c`.
    have hfiveHalves : 0 < (5 / 2 : ℝ) := by norm_num
    exact mul_pos hfiveHalves hc_pos

/-- Helper for Chapter05 Lemma 5.4.19: the symmetric Hessian-side BFGS update admits the
compact projector form built from the exact local `B u` and secant vectors. -/
theorem bfgsHessianUpdate_eq_compactProjectorBase_local
    (B : MatrixN)
    (hB : B.IsSymm)
    (u v : Point)
    (hQuad : dotProduct u (Matrix.toEuclideanLin B u) ≠ 0) :
    bfgsHessianUpdate B u v =
      (1 - (dotProduct u (Matrix.toEuclideanLin B u))⁻¹ •
          Matrix.vecMulVec (Matrix.toEuclideanLin B u) u) *
        B *
        (1 - (dotProduct u v)⁻¹ • Matrix.vecMulVec u v) +
      (dotProduct u v)⁻¹ • Matrix.vecMulVec v v := by
  let a : Point := Matrix.toEuclideanLin B u
  let q : ℝ := dotProduct u (Matrix.toEuclideanLin B u)
  let ρ : ℝ := dotProduct u v
  have hq : q ≠ 0 := hQuad
  have hVecMul : Matrix.vecMul u B = Matrix.toEuclideanLin B u := by
    -- Symmetry turns the row factor `uᵀ B` into the column image `B u`.
    simpa [hB.eq] using Matrix.vecMul_transpose B u
  have hLeft :
      (1 - q⁻¹ • Matrix.vecMulVec a u) * B =
        B - q⁻¹ • Matrix.vecMulVec a a := by
    -- Apply the left projector once and collapse `uᵀ B` to the symmetric image `a = B u`.
    ext i j
    simp [a, q, sub_eq_add_neg, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.dotProduct_mulVec, hVecMul, hq]
  have hKillVec :
      (B - q⁻¹ • Matrix.vecMulVec a a).mulVec u = 0 := by
    -- Expand the rank-one correction once: it subtracts exactly `q⁻¹ * q * a` from `B u = a`.
    have hdotne : B.mulVec u.ofLp ⬝ᵥ u.ofLp ≠ 0 := by
      simpa [a, q, dotProduct_comm] using hq
    ext i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    simp [a, q, Matrix.vecMulVec_mulVec]
    rw [dotProduct_comm]
    field_simp [hdotne]
    ring
  have hCore :
      (1 - q⁻¹ • Matrix.vecMulVec a u) * B * (1 - ρ⁻¹ • Matrix.vecMulVec u v) =
        B - q⁻¹ • Matrix.vecMulVec a a := by
    calc
      (1 - q⁻¹ • Matrix.vecMulVec a u) * B * (1 - ρ⁻¹ • Matrix.vecMulVec u v)
          = (B - q⁻¹ • Matrix.vecMulVec a a) * (1 - ρ⁻¹ • Matrix.vecMulVec u v) := by
              rw [hLeft]
      _ = (B - q⁻¹ • Matrix.vecMulVec a a) -
            ρ⁻¹ • Matrix.vecMulVec ((B - q⁻¹ • Matrix.vecMulVec a a).mulVec u) v := by
              simp [sub_eq_add_neg, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.add_mulVec,
                Matrix.neg_mulVec, Matrix.smul_mulVec]
      _ = B - q⁻¹ • Matrix.vecMulVec a a := by
            rw [hKillVec]
            simp
  have hExplicit :
      bfgsHessianUpdate B u v =
        B + ρ⁻¹ • Matrix.vecMulVec v v - q⁻¹ • Matrix.vecMulVec a a := by
    simpa [a, q, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      bfgsHessianUpdate_eq_explicitBase B hB u v
  -- Match the explicit outer-product form against the compact projector form.
  calc
    bfgsHessianUpdate B u v = B + ρ⁻¹ • Matrix.vecMulVec v v - q⁻¹ • Matrix.vecMulVec a a :=
      hExplicit
    _ = (1 - q⁻¹ • Matrix.vecMulVec a u) * B * (1 - ρ⁻¹ • Matrix.vecMulVec u v) +
          ρ⁻¹ • Matrix.vecMulVec v v := by
            rw [hCore]
            abel_nf
    _ = (1 - (dotProduct u (Matrix.toEuclideanLin B u))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin B u) u) *
          B *
          (1 - (dotProduct u v)⁻¹ • Matrix.vecMulVec u v) +
        (dotProduct u v)⁻¹ • Matrix.vecMulVec v v := by
          simp [a, q, ρ]

/-- Helper for Chapter05 Lemma 5.4.19: the BFGS defect rewrites to the explicit rank-one base
form `E + ρ⁻¹ • v vᵀ - q⁻¹ • a aᵀ`, where `E = B - 1`, `a = B u`, `ρ = uᵀ v`, and
`q = uᵀ a`. -/
theorem bfgsDefect_eq_mixedProjector_add_correctionBundle_local
    (B : MatrixN) (hB : Matrix.IsSymm B) (u v : Point)
    (_hρ : dotProduct u v ≠ 0)
    (hq : dotProduct u (Matrix.toEuclideanLin B u) ≠ 0) :
    let E : MatrixN := B - 1
    let a : Point := Matrix.toEuclideanLin B u
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    bfgsHessianUpdate B u v - 1 =
      E + ρ⁻¹ • Matrix.vecMulVec v v - q⁻¹ • Matrix.vecMulVec a a := by
  dsimp
  rw [bfgsHessianUpdate_eq_explicitBase B hB u v]
  abel_nf

/-- Helper for Chapter05 Lemma 5.4.19: the transpose-side projector sends the weighted model
residual `δ = v - B u` to the exact linear combination `(q / ρ) v - a`, where
`a = B u`, `ρ = uᵀ v`, and `q = uᵀ a`. -/
theorem projectedModelResidual_eq_scaledSecant_minus_action_local
    (B : MatrixN) (u v : Point)
    (hρ : dotProduct u v ≠ 0) :
    let a : Point := Matrix.toEuclideanLin B u
    let δ : Point := v - a
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • v - a := by
  let a : Point := Matrix.toEuclideanLin B u
  let δ : Point := v - a
  let ρ : ℝ := dotProduct u v
  let q : ℝ := dotProduct u a
  let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
  change Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • v - a
  -- Expand the projector action in the frozen `(a, δ, ρ, q, Q)` spelling once and collect the
  -- resulting scalar terms directly.
  apply WithLp.ofLp_injective
  ext i
  simp [Q, δ, a, q, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec, dotProduct_sub]
  field_simp [hρ]
  ring

/-- Helper for Chapter05 Lemma 5.4.19: after isolating the current weighted defect
`E = B̃ - 1`, the next BFGS defect splits into the right-projector core `E * Q`, the explicit
secant-residual bucket, and one mixed cross-correction term written in the stable
`Matrix.toEuclideanLin Q.transpose δ` spelling. -/
theorem bfgsDefect_eq_projectorCore_add_crossCorrection_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      E * Q +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hProjResidual :
      Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • yTilde - a := by
    -- Normalize the projected model residual once so the remaining matrix identity stays
    -- algebraic in the frozen `(E, a, ρ, q, Q)` spelling.
    simpa [a, δ, ρ, q, Q] using
      projectedModelResidual_eq_scaledSecant_minus_action_local Btilde sTilde yTilde hρ
  have hSplit :
      E + ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a =
        E * Q +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := by
    have hErrorApply :
        Matrix.toEuclideanLin E sTilde = a - sTilde := by
      -- Rewrite the current defect action once as the current weighted BFGS action minus the
      -- identity action on the frozen step.
      simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
    have hCore :
        E * Q = E - ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde := by
      -- Expand the right-projector factor only once so the later cancellation happens at the
      -- rank-one level instead of in a fully flattened coordinate expression.
      ext i j
      simp [Q, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg]
    have hCross :
        q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) =
          ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a := by
      -- Pull the scalar `q / ρ` out of the outer product first, then cancel the duplicated `q`
      -- against `q⁻¹`.
      ext i j
      simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
      field_simp [hq]
    calc
      E + ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a
          = E * Q + ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde +
              ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
                rw [hCore]
                abel_nf
      _ = E * Q + ρ⁻¹ • Matrix.vecMulVec (a - sTilde) yTilde +
            ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
              rw [hErrorApply]
      _ = E * Q +
            ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            (ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a) := by
              ext i j
              simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
              ring
      _ = E * Q +
            ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := by
              rw [hCross]
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        = E + ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
            -- First expose the exact explicit BFGS defect bundle from the proved base formula.
            simpa [E, a, ρ, q] using
              bfgsDefect_eq_mixedProjector_add_correctionBundle_local
                Btilde hBtilde sTilde yTilde hρ hq
    _ =
      E * Q +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
        q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := hSplit
    _ =
      E * Q +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
            rw [hProjResidual]

/-- Helper for Chapter05 Lemma 5.4.19: split the mixed cross-correction before taking norms, so
the transported secant-residual bucket and the projected current-error bucket can be bounded
separately. -/
theorem crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  change
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde)
  have hProj :
      Matrix.toEuclideanLin Q.transpose δ =
        Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
          Matrix.toEuclideanLin (Q.transpose * E) sTilde := by
    -- Split `Qᵀ δ` first so the residual and projected-error pieces stay separate in the later
    -- norm bounds.
    simpa [E, Q, a, δ] using
      projectedModelResidual_through_projector_split_local Btilde sTilde yTilde
  have hRankOneSub :
      q⁻¹ • Matrix.vecMulVec a
          (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
            Matrix.toEuclideanLin (Q.transpose * E) sTilde) =
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde) := by
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    ring
  calc
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)
        =
      q⁻¹ • Matrix.vecMulVec a
          (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
            Matrix.toEuclideanLin (Q.transpose * E) sTilde) := by
              rw [hProj]
    _ =
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde) :=
      hRankOneSub

/-- Helper for Chapter05 Lemma 5.4.19: when the weighted defect is symmetric, the transpose-side
projected action is literally the transpose action of the stable right-projector core `E * Q`. -/
theorem projectedErrorAction_eq_rowAction_on_projectedCore_local
    {Q E : MatrixN} {s : Point}
    (hEsymm : E.IsSymm) :
    Matrix.toEuclideanLin (Q.transpose * E) s =
      Matrix.toEuclideanLin (E * Q).transpose s := by
  -- Rewrite the transpose-side spelling once so later bounds can stay on the stable `E * Q`
  -- core rather than chasing `Qᵀ * E`.
  have hMat : Q.transpose * E = (E * Q).transpose := by
    simp [Matrix.transpose_mul, hEsymm.eq]
  simpa [hMat] using congrArg (fun M : MatrixN ↦ Matrix.toEuclideanLin M s) hMat

/-- Helper for Chapter05 Lemma 5.4.19: once the transpose-side weighted defect action is rewritten
in the stable `E * Q` spelling, the projected-error-action bucket is exactly left multiplication
of the same core by the rank-one factor `q⁻¹ a sᵀ`. -/
theorem projectedErrorAction_eq_leftProjector_mul_projectedCore_local
    {Q E : MatrixN} {a s : Point} {q : ℝ}
    (hEsymm : E.IsSymm) :
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s) =
      (q⁻¹ • Matrix.vecMulVec a s) * (E * Q) := by
  -- Route correction: rewrite the transpose-side action onto the stable core before using the
  -- outer-product multiplication identity.
  rw [projectedErrorAction_eq_rowAction_on_projectedCore_local hEsymm]
  have hVec :
      Matrix.toEuclideanLin (E * Q).transpose s = WithLp.toLp 2 (Matrix.vecMul s.ofLp (E * Q)) := by
    apply WithLp.ofLp_injective
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      (Matrix.vecMul_transpose (E * Q).transpose s.ofLp).symm
  calc
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (E * Q).transpose s)
        = q⁻¹ • (Matrix.vecMulVec a s * (E * Q)) := by
            rw [hVec, Matrix.vecMulVec_mul]
    _ = (q⁻¹ • Matrix.vecMulVec a s) * (E * Q) := by
          simp

/-- Helper for Chapter05 Lemma 5.4.19: after rewriting the mixed cross correction through the
projected-model residual `δ = ỹ - B̃ s̃`, the unstable part of the BFGS defect recouples to the
exact `E * Q + q⁻¹ • a (Qᵀ δ)ᵀ` normal form. -/
theorem coupledDefect_normalForm_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) =
      E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hEsymm : E.IsSymm := by
    -- The weighted defect inherits symmetry from the weighted Hessian stage once and for all.
    change (Btilde - 1).transpose = Btilde - 1
    simp [Matrix.transpose_sub, hBtilde.eq]
  have hCrossRewrite :
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) := by
    -- Split `Qᵀ δ` into the transported secant residual and projected-error piece, then move the
    -- latter back into the stable `E * Q` spelling.
    rw [crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local Btilde sTilde yTilde]
    rw [projectedErrorAction_eq_leftProjector_mul_projectedCore_local hEsymm]
  -- Reassemble the unstable block after the exact recoupling so the later norm estimate can stay
  -- on the coupled `Qᵀ δ` normal form.
  calc
    ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)))
        =
      E * Q +
        (q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q)) := by
            -- Route correction: use the stable sibling regrouping shape instead of reopening the
            -- entrywise rank-one algebra here.
            rw [Matrix.sub_mul, Matrix.one_mul]
            abel_nf
    _ =
      E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
        rw [hCrossRewrite]

/-- Helper for Chapter05 Lemma 5.4.19: the recoupled unstable block is exactly the explicit
rank-one-difference core `E + ρ⁻¹ • s̃ ỹᵀ - q⁻¹ • a aᵀ`. -/
theorem coupledCore_eq_explicitRankOneDifference_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
      E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hProjResidual :
      Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • yTilde - a := by
    -- Normalize the projected model residual once so the remaining identity is algebraic in the
    -- frozen `(E, a, δ, ρ, q, Q)` spelling.
    simpa [a, δ, ρ, q, Q] using
      projectedModelResidual_eq_scaledSecant_minus_action_local Btilde sTilde yTilde hρ
  have hCore :
      E * Q = E - ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde := by
    -- Expand the right-projector factor once so the `a - s̃` cancellation is exposed at the
    -- rank-one level.
    ext i j
    simp [Q, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg]
  have hErrorApply :
      Matrix.toEuclideanLin E sTilde = a - sTilde := by
    -- Rewrite the weighted defect action as the weighted model action minus the original step.
    simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  have hCross :
      q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) =
        ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a := by
    -- Pull the scalar `q / ρ` out of the rank-one factor and cancel the duplicated `q`.
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    field_simp [hq]
  calc
    E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)
        = E * Q + q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := by
            rw [hProjResidual]
    _ = (E - ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde) +
          (ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a) := by
            rw [hCore, hCross]
    _ = (E - ρ⁻¹ • Matrix.vecMulVec (a - sTilde) yTilde) +
          (ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a) := by
            rw [hErrorApply]
    _ = E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
            ext i j
            simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
            ring

/-- Helper for Chapter05 Lemma 5.4.19: the projected-error-action bucket is controlled by the
right-projector core norm once the outer-product factor and the transpose-side action are bounded
separately. -/
theorem projectedErrorAction_norm_le_scaledProjectedCore_local
    {Q E : MatrixN} {a s : Point} {q : ℝ}
    (hEsymm : E.IsSymm) :
    ‖q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s)‖ ≤
      |q|⁻¹ * ‖a‖ * frobeniusDfpFrobeniusNorm (E * Q) * ‖s‖ := by
  have hScaledRankOne :
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s) =
        Matrix.vecMulVec ((q⁻¹ : ℝ) • a) (Matrix.toEuclideanLin (Q.transpose * E) s) := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  calc
    ‖q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s)‖
        = ‖Matrix.vecMulVec ((q⁻¹ : ℝ) • a) (Matrix.toEuclideanLin (Q.transpose * E) s)‖ := by
            rw [hScaledRankOne]
    _ ≤ ‖((q⁻¹ : ℝ) • a)‖ * ‖Matrix.toEuclideanLin (Q.transpose * E) s‖ := by
          exact vecMulVec_opNorm_le_mul_local ((q⁻¹ : ℝ) • a)
            (Matrix.toEuclideanLin (Q.transpose * E) s)
    _ ≤ ‖((q⁻¹ : ℝ) • a)‖ * (frobeniusDfpFrobeniusNorm (E * Q) * ‖s‖) := by
          exact mul_le_mul_of_nonneg_left
            (leftProjectedAction_norm_le_projectedCore_local hEsymm)
            (norm_nonneg _)
    _ = |q|⁻¹ * ‖a‖ * frobeniusDfpFrobeniusNorm (E * Q) * ‖s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring_nf

/-- Helper for Chapter05 Lemma 5.4.19: after splitting the mixed cross correction into the
transported secant-residual bucket and the projected current-error bucket, the latter can be
recombined exactly with the stable right-projector core. -/
theorem bfgsDefect_eq_leftProjectedCore_plus_residualBundle_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hEsymm : E.IsSymm := by
    -- The current weighted defect inherits symmetry from the frozen weighted Hessian stage.
    change (Btilde - 1).transpose = Btilde - 1
    simp [Matrix.transpose_sub, hBtilde.eq]
  have hSplit :
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) := by
    -- Rewrite the mixed correction through the secant residual and then move the projected
    -- current-error term back into the stable `E * Q` core.
    rw [crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local Btilde sTilde yTilde]
    rw [projectedErrorAction_eq_leftProjector_mul_projectedCore_local hEsymm]
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        = E * Q +
            ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
              -- First expose the stable right-projector core and the mixed correction bundle.
              simpa [E, a, δ, ρ, q, Q] using
                bfgsDefect_eq_projectorCore_add_crossCorrection_local
                  Btilde hBtilde sTilde yTilde hρ hq
    _ = E * Q +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
            (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q)) := by
            rw [hSplit]
    _ =
        (E * Q - (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q)) +
          (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
            abel_nf
    _ = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
            congr 1
            symm
            simpa [Matrix.sub_mul, Matrix.one_mul]

/-- Helper for Chapter05 Lemma 5.4.19: refining the exact
`leftProjectedCore + residualBundle` splitting by writing `a = s̃ + E s̃` isolates the
secant-only rank-one remainder from the genuinely `E`-linear correction term. -/
theorem bfgsDefect_eq_leftProjectedCore_plus_secantAndErrorResidual_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    let projectedResidual : Point := Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec sTilde projectedResidual) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  set projectedResidual : Point := Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)
  have hErrorApply :
      Matrix.toEuclideanLin E sTilde = a - sTilde := by
    -- Rewrite the weighted defect action once as the weighted Hessian action minus the identity
    -- action on the frozen step.
    simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  have hADecomp :
      a = sTilde + Matrix.toEuclideanLin E sTilde := by
    -- Express the weighted model action as the original step plus the current weighted defect
    -- action before splitting the remaining rank-one correction.
    rw [hErrorApply]
    abel_nf
  have hRankOneSplit :
      q⁻¹ • Matrix.vecMulVec a projectedResidual =
        q⁻¹ • Matrix.vecMulVec sTilde projectedResidual +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual := by
    -- Distribute the outer product across `a = s̃ + E s̃`.
    ext i j
    simp [Matrix.vecMulVec_apply, hADecomp]
    ring
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a projectedResidual) := by
            -- First keep the existing exact stage splitting and only rename the projected
            -- secant residual once.
            change
              bfgsHessianUpdate Btilde sTilde yTilde - 1 =
                (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
                  (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
                    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)))
            simpa [E, a, ρ, q, Q] using
              bfgsDefect_eq_leftProjectedCore_plus_residualBundle_local
                Btilde
                hBtilde
                sTilde
                yTilde
                hρ
                hq
    _ =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (q⁻¹ • Matrix.vecMulVec sTilde projectedResidual +
            q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual)) := by
            rw [hRankOneSplit]
    _ =
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec sTilde projectedResidual) := by
            calc
              (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
                  (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
                    (q⁻¹ • Matrix.vecMulVec sTilde projectedResidual +
                      q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual))
                  =
                (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
                  q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual +
                    (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
                      q⁻¹ • Matrix.vecMulVec sTilde projectedResidual) := by
                        abel_nf
              _ =
                ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
                    q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
                  ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
                    q⁻¹ • Matrix.vecMulVec sTilde projectedResidual) := by
                      simp [ρ, add_assoc]

/-- Helper for Chapter05 Lemma 5.4.19: the transpose-side projector sends the pure secant
residual `ỹ - s̃` to the explicit curvature-scaled secant combination
`((‖s̃‖² / ρ) • ỹ) - s̃`, where `ρ = s̃ᵀ ỹ`. -/
theorem projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0) :
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) =
      ((‖sTilde‖ ^ (2 : ℕ) / ρ) • yTilde) - sTilde := by
  dsimp
  have hsSq :
      dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  -- Expand the frozen projector `Qᵀ` once and then collect the scalar secant-curvature terms.
  apply WithLp.ofLp_injective
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, hsSq]
  field_simp [hρ]
  ring

/-- Helper for Chapter05 Lemma 5.4.19: on the one-third secant range, the normalized projector
residual `Qᵀ (ỹ - s̃)` is already `O(βₖ ‖s̃‖)` with a coarse universal constant `3`. -/
theorem projectedSecantResidual_norm_le_three_mul_beta_step_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hρ : 0 < dotProduct sTilde yTilde) :
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    ‖Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)‖ ≤ (3 : ℝ) * βk * ‖sTilde‖ := by
  dsimp
  rcases weightedSecantCurvatureBounds_local hβk hres hsTilde with
    ⟨hCurvLower, _hCurvNe, _hyNorm⟩
  have hsNorm_pos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
  have hCoeffLe :
      ‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde ≤ (1 - βk)⁻¹ := by
    have h1mb_pos : 0 < 1 - βk := by
      nlinarith [hβk.2]
    have hMain :
        ‖sTilde‖ ^ (2 : ℕ) ≤ dotProduct sTilde yTilde / (1 - βk) := by
      exact (le_div_iff₀ h1mb_pos).2 (by simpa [mul_comm, mul_left_comm, mul_assoc] using hCurvLower)
    have hMain' :
        ‖sTilde‖ ^ (2 : ℕ) ≤ (1 - βk)⁻¹ * dotProduct sTilde yTilde := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hMain
    exact (div_le_iff₀ hρ).2 hMain'
  have hFirstCore :
      (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖ ≤
        (3 / 2 : ℝ) * βk * ‖sTilde‖ := by
    calc
      (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖
          ≤ (1 - βk)⁻¹ * ‖yTilde - sTilde‖ := by
              exact mul_le_mul_of_nonneg_right hCoeffLe (norm_nonneg _)
      _ = ((1 - βk)⁻¹ * (‖yTilde - sTilde‖ / ‖sTilde‖)) * ‖sTilde‖ := by
            field_simp [hsNorm_pos.ne']
      _ ≤ ((3 / 2 : ℝ) * βk) * ‖sTilde‖ := by
            exact mul_le_mul_of_nonneg_right
              (weightedResidualCoefficient_le_threeHalves_mul_beta_local hβk hres hsTilde)
              (norm_nonneg _)
      _ = (3 / 2 : ℝ) * βk * ‖sTilde‖ := by
            ring
  have hCoeffResidual :
      |(‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1| * ‖sTilde‖ ≤
        (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖ := by
    have hRewrite :
        (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1 =
          dotProduct sTilde (sTilde - yTilde) / dotProduct sTilde yTilde := by
      have hsSq :
          dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
        simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
      rw [← hsSq, dotProduct_sub]
      field_simp [hρ.ne']
    have hDotAbs :
        |dotProduct sTilde (sTilde - yTilde)| ≤ ‖sTilde‖ * ‖yTilde - sTilde‖ := by
      have hDotAbs' :
          |dotProduct sTilde (sTilde - yTilde)| ≤ ‖sTilde‖ * ‖sTilde - yTilde‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm] using
          (abs_real_inner_le_norm sTilde (sTilde - yTilde))
      simpa [norm_sub_rev] using hDotAbs'
    have hBase :
        |dotProduct sTilde (sTilde - yTilde)| * ‖sTilde‖ ≤
          ‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖ := by
      calc
        |dotProduct sTilde (sTilde - yTilde)| * ‖sTilde‖
            ≤ (‖sTilde‖ * ‖yTilde - sTilde‖) * ‖sTilde‖ := by
                exact mul_le_mul_of_nonneg_right hDotAbs (norm_nonneg _)
        _ = ‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖ := by
              ring
    rw [hRewrite, abs_div, abs_of_pos hρ]
    calc
      |dotProduct sTilde (sTilde - yTilde)| / dotProduct sTilde yTilde * ‖sTilde‖
          = (|dotProduct sTilde (sTilde - yTilde)| * ‖sTilde‖) / dotProduct sTilde yTilde := by
              field_simp [hρ.ne']
      _ ≤ (‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖) / dotProduct sTilde yTilde := by
            exact div_le_div_of_nonneg_right hBase hρ.le
      _ = (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖ := by
            field_simp [hρ.ne']
  have hSecantSplit :
      ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde =
        ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • (yTilde - sTilde)) +
          (((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1) • sTilde) := by
    ext i
    simp
    ring
  calc
    ‖Matrix.toEuclideanLin
        (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde).transpose
        (yTilde - sTilde)‖
        =
      ‖((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde‖ := by
            rw [projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
              sTilde yTilde hρ.ne']
    _ =
      ‖((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • (yTilde - sTilde)) +
          (((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1) • sTilde)‖ := by
            rw [hSecantSplit]
    _ ≤ ‖((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • (yTilde - sTilde))‖ +
          ‖(((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1) • sTilde)‖ := by
            exact norm_add_le _ _
    _ ≤ (3 / 2 : ℝ) * βk * ‖sTilde‖ + (3 / 2 : ℝ) * βk * ‖sTilde‖ := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact hFirstCore
          · rw [norm_smul, Real.norm_eq_abs]
            exact hCoeffResidual.trans hFirstCore
    _ = (3 : ℝ) * βk * ‖sTilde‖ := by
          ring

/-- Helper for Chapter05 Lemma 5.4.19: subtracting the exact normalized secant tail from the
next BFGS defect leaves only the projector-controlled remainder and the reciprocal-gap bucket
built from the projected secant residual. -/
theorem bfgsDefect_sub_normalizedSecantTail_eq_projectorRemainder_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0)
    (hsTilde : sTilde ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    let projectedResidual : Point := Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) =
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
        (((q⁻¹ - (‖sTilde‖ ^ (2 : ℕ))⁻¹) : ℝ) •
          Matrix.vecMulVec sTilde projectedResidual) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  set projectedResidual : Point := Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)
  have hsNormSq_ne : ‖sTilde‖ ^ (2 : ℕ) ≠ 0 := by
    -- The normalized secant tail uses `‖s̃‖⁻²`, so record the nonvanishing weighted step once.
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hsTilde)
  have hProjectedResidual :
      projectedResidual =
        ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde := by
    -- Normalize the projected secant residual once before separating the exact secant tail.
    unfold projectedResidual
    change Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) =
      ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde
    simpa [ρ, Q] using
      projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
        sTilde
        yTilde
        hρ
  have hSecantTail :
      (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec sTilde projectedResidual) =
        ((ρ⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) +
            (((q⁻¹ - (‖sTilde‖ ^ (2 : ℕ))⁻¹) : ℝ) •
              Matrix.vecMulVec sTilde projectedResidual)) := by
    -- Route correction: isolate the exact `E = 0` survivor and keep only the reciprocal-gap term
    -- in the remainder that still needs an `‖E‖`-multiplicative estimate.
    rw [hProjectedResidual]
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg, pow_two, ρ]
    field_simp [hρ, hq, hsNormSq_ne]
    ring_nf
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)
        =
      (((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
            q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
          (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec sTilde projectedResidual)) -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
            -- First split the next defect into the left-projector core and the two residual
            -- buckets before subtracting the normalized secant tail.
            rw [bfgsDefect_eq_leftProjectedCore_plus_secantAndErrorResidual_local
              Btilde hBtilde sTilde yTilde hρ hq]
    _ =
      (((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
            q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
          (((ρ⁻¹ • Matrix.vecMulVec yTilde yTilde -
                (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) +
              (((q⁻¹ - (‖sTilde‖ ^ (2 : ℕ))⁻¹) : ℝ) •
                Matrix.vecMulVec sTilde projectedResidual))) -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) := by
            rw [hSecantTail]
    _ =
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
        (((q⁻¹ - (‖sTilde‖ ^ (2 : ℕ))⁻¹) : ℝ) •
          Matrix.vecMulVec sTilde projectedResidual) := by
            ext i j
            simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
            ring

/-- Helper for Chapter05 Lemma 5.4.19: the explicit secant-residual bucket from the repaired
`projectorCore + residual` splitting is already `O(σk)` after replacing `βk` by the fixed local
sigma multiplier. -/
theorem weightedStageSecantResidualSigmaBound_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    let σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ ≤
      (2 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  set σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
  rcases weightedSecantRelativeBoundOnBallLocal h A k hρ hβ hxk hxk1 with
    ⟨hRes, hβIcc⟩
  rcases weightedCurvatureDenominatorsLocal h A k hρ hβ hxk hxk1 with
    ⟨hsTilde, hCurv, _hSecantNe, _hQuad⟩
  have hResTilde : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
    simpa [sTilde, yTilde, βk] using hRes
  have hCurvTilde : 0 < dotProduct sTilde yTilde := by
    simpa [sTilde, yTilde] using hCurv
  have hBucket :
      ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ ≤ 2 * βk := by
    -- First spend the one-third residual bound on the explicit secant bucket alone.
    simpa [βk] using
      weightedResidualCrossBucketBound_local hβIcc hResTilde hsTilde hCurvTilde
  have hBetaPkg :
      βk ≤ (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) * σk ∧
        0 < ‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1 ∧
        0 < (5 / 2 : ℝ) * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) := by
    -- Then replace the exact stage coefficient `βk` by the fixed sigma multiplier.
    simpa [Gstar, S, σk, βk] using betaBoundBySigmaMultiplier_local h A k
  calc
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ ≤ 2 * βk := hBucket
    _ ≤ 2 * ((‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) * σk) := by
          gcongr
          exact hBetaPkg.1
    _ = (2 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          ring

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius inner product of two rank-one matrices
`u vᵀ` and `u' v'ᵀ` factors as the product of the corresponding vector dot products. -/
lemma inner_vecMulVec_vecMulVec_local
    (u v u' v' : Point) :
    (∑ i, ∑ j, Matrix.vecMulVec u v i j * Matrix.vecMulVec u' v' i j) =
      dotProduct u u' * dotProduct v v' := by
  -- Expand the Frobenius inner product entrywise so the two finite sums separate into the two
  -- vector dot products.
  calc
    (∑ i, ∑ j, Matrix.vecMulVec u v i j * Matrix.vecMulVec u' v' i j)
        = ∑ i, ∑ j, (u i * u' i) * (v j * v' j) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            refine Finset.sum_congr rfl ?_
            intro j _
            simp [Matrix.vecMulVec_apply]
            ring
    _ = ∑ i, (u i * u' i) * ∑ j, (v j * v' j) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.mul_sum]
    _ = (∑ i, u i * u' i) * ∑ j, (v j * v' j) := by
          rw [← Finset.sum_mul]
    _ = dotProduct u u' * dotProduct v v' := by
          simp [dotProduct]

/-- Helper for Chapter05 Lemma 5.4.19: use the entrywise Frobenius pairing as the exported
`Inner` structure on `MatrixN` so later helper lemmas can state orthogonality directly. -/
instance instInnerMatrixN : Inner ℝ MatrixN where
  inner M N := ∑ i, ∑ j, M i j * N i j

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius pairing of two rank-one matrices factors as
the product of the corresponding vector dot products. -/
lemma matrixInner_vecMulVec_vecMulVec_local
    (u v u' v' : Point) :
    inner ℝ (Matrix.vecMulVec u v) (Matrix.vecMulVec u' v') =
      dotProduct u u' * dotProduct v v' := by
  -- Rewrite the Frobenius inner product entrywise so the existing rank-one sum identity applies.
  change (∑ i, ∑ j, Matrix.vecMulVec u v i j * Matrix.vecMulVec u' v' i j) =
    dotProduct u u' * dotProduct v v'
  simpa using inner_vecMulVec_vecMulVec_local u v u' v'

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius pairing on `MatrixN` is symmetric. -/
lemma matrixInner_symm_local
    (M N : MatrixN) :
    inner ℝ M N = inner ℝ N M := by
  -- Swap the two factors entrywise; over `ℝ` the scalar product is commutative.
  change (∑ i, ∑ j, M i j * N i j) = ∑ i, ∑ j, N i j * M i j
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius pairing is additive in the right input. -/
lemma matrixInner_add_right_local
    (M N P : MatrixN) :
    inner ℝ M (N + P) = inner ℝ M N + inner ℝ M P := by
  -- Distribute the entrywise product across the right summand.
  change (∑ i, ∑ j, M i j * (N i j + P i j)) =
    (∑ i, ∑ j, M i j * N i j) + ∑ i, ∑ j, M i j * P i j
  simp [mul_add, Finset.sum_add_distrib]

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius pairing is additive in the left input. -/
lemma matrixInner_add_left_local
    (M N P : MatrixN) :
    inner ℝ (M + N) P = inner ℝ M P + inner ℝ N P := by
  -- Reduce left additivity to the entrywise distributive law.
  change (∑ i, ∑ j, (M i j + N i j) * P i j) =
    (∑ i, ∑ j, M i j * P i j) + ∑ i, ∑ j, N i j * P i j
  simp [add_mul, Finset.sum_add_distrib]

/-- Helper for Chapter05 Lemma 5.4.19: scalar factors pull out of the Frobenius pairing on both
inputs. -/
lemma matrixInner_smul_left_right_local
    (c d : ℝ) (M N : MatrixN) :
    inner ℝ (c • M) (d • N) = (c * d) * inner ℝ M N := by
  -- Pull both scalar factors outside the entrywise sum in one step.
  change (∑ i, ∑ j, (c • M) i j * (d • N) i j) = (c * d) * ∑ i, ∑ j, M i j * N i j
  simp [mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]

/-- Helper for Chapter05 Lemma 5.4.19: the Frobenius norm square is the Frobenius pairing of a
matrix with itself. -/
lemma frobeniusNorm_sq_eq_matrixInner_self_local
    (M : MatrixN) :
    frobeniusDfpFrobeniusNorm M ^ (2 : ℕ) = inner ℝ M M := by
  have hNorm :
      frobeniusDfpFrobeniusNorm M = Real.sqrt (∑ i, ∑ j, |M i j| ^ (2 : ℕ)) := by
    simpa [frobeniusDfpFrobeniusNorm] using (frobeniusMatrixNorm_eq M)
  have hNonneg :
      0 ≤ ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := by
    refine Finset.sum_nonneg ?_
    intro i _
    refine Finset.sum_nonneg ?_
    intro j _
    positivity
  have hSq :
      frobeniusDfpFrobeniusNorm M ^ (2 : ℕ) = ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := by
    -- Square the explicit Frobenius norm formula once, rather than rewriting under `(^ 2)`.
    calc
      frobeniusDfpFrobeniusNorm M ^ (2 : ℕ)
          = (Real.sqrt (∑ i, ∑ j, |M i j| ^ (2 : ℕ))) ^ (2 : ℕ) := by
              rw [hNorm]
      _ = ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := by
            simpa [pow_two] using (Real.sq_sqrt hNonneg)
  calc
    frobeniusDfpFrobeniusNorm M ^ (2 : ℕ) = ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := hSq
    _ = ∑ i, ∑ j, M i j * M i j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          simpa [pow_two] using (sq_abs (M i j))
    _ = inner ℝ M M := by
          rfl

/-- Helper for Chapter05 Lemma 5.4.19: vanishing Frobenius pairing removes the cross term in the
Frobenius norm square of a sum. -/
lemma frobeniusNorm_sq_add_of_matrixInner_zero_local
    (M N : MatrixN)
    (hMN : inner ℝ M N = 0) :
    frobeniusDfpFrobeniusNorm (M + N) ^ (2 : ℕ) =
      frobeniusDfpFrobeniusNorm M ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm N ^ (2 : ℕ) := by
  -- Expand the Frobenius pairing of `M + N` with itself and delete the cross terms.
  have hNM : inner ℝ N M = 0 := by
    rw [matrixInner_symm_local]
    exact hMN
  calc
    frobeniusDfpFrobeniusNorm (M + N) ^ (2 : ℕ) = inner ℝ (M + N) (M + N) := by
          exact frobeniusNorm_sq_eq_matrixInner_self_local (M + N)
    _ = inner ℝ M M + inner ℝ M N + (inner ℝ N M + inner ℝ N N) := by
          rw [matrixInner_add_left_local, matrixInner_add_right_local, matrixInner_add_right_local]
    _ = inner ℝ M M + inner ℝ N N := by
          rw [hMN, hNM]
          abel_nf
    _ = frobeniusDfpFrobeniusNorm M ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm N ^ (2 : ℕ) := by
          rw [frobeniusNorm_sq_eq_matrixInner_self_local M,
            frobeniusNorm_sq_eq_matrixInner_self_local N]

/-- Helper for Chapter05 Lemma 5.4.19: conjugating a positive-definite stage by the invertible
square-root weight preserves positive definiteness in the local weighted coordinates. -/
theorem conjugatedPosDef_local
    {S B : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (hBpos : B.PosDef) :
    (S⁻¹ * B * S⁻¹).PosDef := by
  have hSinvDet : IsUnit (S⁻¹).det := Matrix.isUnit_nonsing_inv_det S hSdet
  have hSinvUnit : IsUnit (S⁻¹) := (Matrix.isUnit_iff_isUnit_det (S⁻¹)).2 hSinvDet
  have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
    -- Inversion preserves the symmetry of the fixed square-root weight.
    simpa [hSsymm.eq] using Matrix.transpose_nonsing_inv S
  -- Collapse the star on `S⁻¹` and use the standard positive-definite conjugation theorem.
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hSinvTrans,
    Matrix.mul_assoc] using
    ((Matrix.IsUnit.posDef_star_right_conjugate_iff hSinvUnit).2 hBpos)

/-- Helper for Chapter05 Lemma 5.4.19: in the orthogonal decomposition
`ỹ = (1 + λ) s̃ + p`, the exact normalized secant tail has the stated Frobenius square. -/
theorem normalizedSecantTail_orthogonalSquare_local
    {sTilde p : Point} {lam : ℝ}
    (hsTilde : sTilde ≠ 0)
    (hpOrth : dotProduct p sTilde = 0)
    (hlam : 0 < 1 + lam) :
    let nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
    let yTilde : Point := (1 + lam) • sTilde + p
    let T : MatrixN :=
      (((dotProduct sTilde yTilde)⁻¹ : ℝ) • Matrix.vecMulVec yTilde yTilde) -
        (nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde)
    frobeniusDfpFrobeniusNorm T ^ (2 : ℕ) =
      lam ^ (2 : ℕ) + 2 * (‖p‖ ^ (2 : ℕ) / nrm2) +
        ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
  dsimp
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  set yTilde : Point := (1 + lam) • sTilde + p
  set T : MatrixN :=
    (((dotProduct sTilde yTilde)⁻¹ : ℝ) • Matrix.vecMulVec yTilde yTilde) -
      (nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde)
  let A : MatrixN := ((lam * nrm2⁻¹ : ℝ) • Matrix.vecMulVec sTilde sTilde)
  let B1 : MatrixN := nrm2⁻¹ • Matrix.vecMulVec sTilde p
  let B2 : MatrixN := nrm2⁻¹ • Matrix.vecMulVec p sTilde
  let C : MatrixN := (((1 + lam) * nrm2)⁻¹ : ℝ) • Matrix.vecMulVec p p
  have hsNormSq_pos : 0 < nrm2 := by
    -- The step norm squared is positive because the step is nonzero.
    exact pow_pos (norm_pos_iff.mpr hsTilde) 2
  have hsNormSq_ne : nrm2 ≠ 0 := hsNormSq_pos.ne'
  have hρ :
      dotProduct sTilde yTilde = (1 + lam) * nrm2 := by
    -- Orthogonality removes the `p`-cross term in the secant denominator.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    calc
      dotProduct sTilde yTilde
          = dotProduct sTilde ((1 + lam) • sTilde + p) := by
              simp [yTilde]
      _ = (1 + lam) * nrm2 := by
            have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
              simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
            simp [dotProduct_add, dotProduct_smul, hDotSelf, hpOrth']
  have hTdecomp : T = A + B1 + B2 + C := by
    -- Expand `ỹ = (1 + λ) s̃ + p` and separate the exact tail into the orthogonal rank-one
    -- pieces used by the square calculation.
    have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
      simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    ext i j
    simp [T, A, B1, B2, C, yTilde, Matrix.vecMulVec_apply, sub_eq_add_neg, hDotSelf, hpOrth']
    field_simp [hsNormSq_ne, hlam.ne']
    ring
  have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
    -- Freeze the weighted step self-pairing once so all later Frobenius-square identities use
    -- the same scalar denominator.
    simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hpNormSq : dotProduct p p = ‖p‖ ^ (2 : ℕ) := by
    -- The orthogonal remainder norm square is its Euclidean self-pairing.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq p).symm
  have hAB1 : inner ℝ A B1 = 0 := by
    -- The `s̃ s̃ᵀ` and `s̃ pᵀ` pieces are Frobenius-orthogonal because `p ⟂ s̃`.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [A, B1, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hAB2 : inner ℝ A B2 = 0 := by
    -- The same orthogonality removes the `p s̃ᵀ` cross term.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [A, B2, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hAC : inner ℝ A C = 0 := by
    -- The `p pᵀ` block is likewise orthogonal to the `s̃ s̃ᵀ` block.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [A, C, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hB1B2 : inner ℝ B1 B2 = 0 := by
    -- The two mixed rank-one terms are orthogonal because both mixed vector pairings vanish.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [B1, B2, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hB1C : inner ℝ B1 C = 0 := by
    -- The `s̃ pᵀ` block is orthogonal to the pure `p pᵀ` tail.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [B1, C, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hB2C : inner ℝ B2 C = 0 := by
    -- The `p s̃ᵀ` block is orthogonal to the same pure tail for the same reason.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [B2, C, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hA_sq :
      frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) = lam ^ (2 : ℕ) := by
    -- Compute the Frobenius square directly from the rank-one inner-product factorization.
    calc
      frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) = inner ℝ A A := by
            exact frobeniusNorm_sq_eq_matrixInner_self_local A
      _ = (lam * nrm2⁻¹) ^ (2 : ℕ) * (dotProduct sTilde sTilde) ^ (2 : ℕ) := by
            simp [A, pow_two, matrixInner_smul_left_right_local,
              matrixInner_vecMulVec_vecMulVec_local]
      _ = lam ^ (2 : ℕ) := by
            rw [hDotSelf]
            field_simp [hsNormSq_ne]
  have hB_sq :
      frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) = 2 * (‖p‖ ^ (2 : ℕ) / nrm2) := by
    -- The two mixed rank-one pieces have equal norm and zero Frobenius pairing.
    have hB1_sq :
        frobeniusDfpFrobeniusNorm B1 ^ (2 : ℕ) = ‖p‖ ^ (2 : ℕ) / nrm2 := by
      calc
        frobeniusDfpFrobeniusNorm B1 ^ (2 : ℕ) = inner ℝ B1 B1 := by
              exact frobeniusNorm_sq_eq_matrixInner_self_local B1
        _ = (nrm2⁻¹) ^ (2 : ℕ) * (dotProduct sTilde sTilde * dotProduct p p) := by
              simp [B1, pow_two, matrixInner_smul_left_right_local,
                matrixInner_vecMulVec_vecMulVec_local]
        _ = ‖p‖ ^ (2 : ℕ) / nrm2 := by
              rw [hDotSelf, hpNormSq]
              field_simp [hsNormSq_ne]
    have hB2_sq :
        frobeniusDfpFrobeniusNorm B2 ^ (2 : ℕ) = ‖p‖ ^ (2 : ℕ) / nrm2 := by
      calc
        frobeniusDfpFrobeniusNorm B2 ^ (2 : ℕ) = inner ℝ B2 B2 := by
              exact frobeniusNorm_sq_eq_matrixInner_self_local B2
        _ = (nrm2⁻¹) ^ (2 : ℕ) * (dotProduct p p * dotProduct sTilde sTilde) := by
              simp [B2, pow_two, matrixInner_smul_left_right_local,
                matrixInner_vecMulVec_vecMulVec_local]
        _ = ‖p‖ ^ (2 : ℕ) / nrm2 := by
              rw [hDotSelf, hpNormSq]
              field_simp [hsNormSq_ne]
    have hOrth : inner ℝ B1 B2 = 0 := hB1B2
    calc
      frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) =
          frobeniusDfpFrobeniusNorm B1 ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm B2 ^ (2 : ℕ) := by
            simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local B1 B2 hOrth
      _ = 2 * (‖p‖ ^ (2 : ℕ) / nrm2) := by
            rw [hB1_sq, hB2_sq]
            ring
  have hC_sq :
      frobeniusDfpFrobeniusNorm C ^ (2 : ℕ) =
        ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
    calc
      frobeniusDfpFrobeniusNorm C ^ (2 : ℕ) = inner ℝ C C := by
            exact frobeniusNorm_sq_eq_matrixInner_self_local C
      _ =
        (((1 + lam) * nrm2)⁻¹) ^ (2 : ℕ) * (dotProduct p p) ^ (2 : ℕ) := by
            simp [C, pow_two, matrixInner_smul_left_right_local,
              matrixInner_vecMulVec_vecMulVec_local]
      _ = ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
            rw [hpNormSq]
            field_simp [hsNormSq_ne, hlam.ne']
  have hA_BC : inner ℝ A (B1 + B2 + C) = 0 := by
    -- The `s̃ s̃ᵀ` block is orthogonal to the full mixed-plus-tail remainder.
    rw [matrixInner_add_right_local, matrixInner_add_right_local, hAB1, hAB2, hAC]
    ring
  have hBC : inner ℝ (B1 + B2) C = 0 := by
    -- The mixed part is orthogonal to the pure `p pᵀ` tail.
    rw [matrixInner_add_left_local, hB1C, hB2C]
    ring
  have hMainSplit :
      frobeniusDfpFrobeniusNorm (A + (B1 + B2 + C)) ^ (2 : ℕ) =
        frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) := by
    simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local A (B1 + B2 + C) hA_BC
  have hTailSplit :
      frobeniusDfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) =
        frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm C ^ (2 : ℕ) := by
    simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local (B1 + B2) C hBC
  have hAssoc : T = A + (B1 + B2 + C) := by
    rw [hTdecomp]
    abel_nf
  calc
    frobeniusDfpFrobeniusNorm T ^ (2 : ℕ) = frobeniusDfpFrobeniusNorm (A + (B1 + B2 + C)) ^ (2 : ℕ) := by
          rw [hAssoc]
    _ = frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) := hMainSplit
    _ =
        frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) +
          (frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm C ^ (2 : ℕ)) := by
          rw [hTailSplit]
    _ = lam ^ (2 : ℕ) + 2 * (‖p‖ ^ (2 : ℕ) / nrm2) +
          ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
          rw [hA_sq, hB_sq, hC_sq]
          ring
/-
  let _ := Matrix.frobeniusNormedAddCommGroup (Fin n) (Fin n) ℝ
  dsimp
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  set yTilde : Point := (1 + lam) • sTilde + p
  set T : MatrixN :=
    (((dotProduct sTilde yTilde)⁻¹ : ℝ) • Matrix.vecMulVec yTilde yTilde) -
      (nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde)
  let A : MatrixN := ((lam * nrm2⁻¹ : ℝ) • Matrix.vecMulVec sTilde sTilde)
  let B1 : MatrixN := nrm2⁻¹ • Matrix.vecMulVec sTilde p
  let B2 : MatrixN := nrm2⁻¹ • Matrix.vecMulVec p sTilde
  let C : MatrixN := (((1 + lam) * nrm2)⁻¹ : ℝ) • Matrix.vecMulVec p p
  have hsNormSq_pos : 0 < nrm2 := by
    -- The step norm squared is positive because the step is nonzero.
    exact pow_pos (norm_pos_iff.mpr hsTilde) 2
  have hsNormSq_ne : nrm2 ≠ 0 := hsNormSq_pos.ne'
  have hρ :
      dotProduct sTilde yTilde = (1 + lam) * nrm2 := by
    -- Orthogonality removes the `p`-cross term in the secant denominator.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    calc
      dotProduct sTilde yTilde
          = dotProduct sTilde ((1 + lam) • sTilde + p) := by
              simp [yTilde]
      _ = (1 + lam) * nrm2 := by
            have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
              simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
            simp [dotProduct_add, dotProduct_smul, hDotSelf, hpOrth']
  have hTdecomp : T = A + B1 + B2 + C := by
    -- Expand `ỹ = (1 + λ) s̃ + p` and separate the exact tail into the orthogonal rank-one
    -- pieces used by the square calculation.
    have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
      simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    ext i j
    simp [T, A, B1, B2, C, yTilde, Matrix.vecMulVec_apply, sub_eq_add_neg, hDotSelf, hpOrth']
    field_simp [hsNormSq_ne, hlam.ne']
    ring
  have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
    -- Freeze the weighted step self-pairing once so all later Frobenius-square identities use
    -- the same scalar denominator.
    simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hpNormSq : dotProduct p p = ‖p‖ ^ (2 : ℕ) := by
    -- The orthogonal remainder norm square is its Euclidean self-pairing.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq p).symm
  have hAB1 : inner ℝ A B1 = 0 := by
    -- The `s̃ s̃ᵀ` and `s̃ pᵀ` pieces are Frobenius-orthogonal because `p ⟂ s̃`.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [A, B1, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hAB2 : inner ℝ A B2 = 0 := by
    -- The same orthogonality removes the `p s̃ᵀ` cross term.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [A, B2, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hAC : inner ℝ A C = 0 := by
    -- The `p pᵀ` block is likewise orthogonal to the `s̃ s̃ᵀ` block.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [A, C, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hB1B2 : inner ℝ B1 B2 = 0 := by
    -- The two mixed rank-one terms are orthogonal because both mixed vector pairings vanish.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [B1, B2, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hB1C : inner ℝ B1 C = 0 := by
    -- The `s̃ pᵀ` block is orthogonal to the pure `p pᵀ` tail.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [B1, C, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hB2C : inner ℝ B2 C = 0 := by
    -- The `p s̃ᵀ` block is orthogonal to the pure `p pᵀ` tail for the same reason.
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    simp [B2, C, matrixInner_smul_left_right_local, matrixInner_vecMulVec_vecMulVec_local,
      hpOrth, hpOrth']
  have hA_sq :
      frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) = lam ^ (2 : ℕ) := by
    -- Compute the Frobenius square directly from the rank-one inner-product factorization.
    calc
      frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) = inner ℝ A A := by
            exact frobeniusNorm_sq_eq_matrixInner_self_local A
      _ = (lam * nrm2⁻¹) ^ (2 : ℕ) * (dotProduct sTilde sTilde) ^ (2 : ℕ) := by
            simp [A, pow_two, matrixInner_smul_left_right_local,
              matrixInner_vecMulVec_vecMulVec_local]
      _ = lam ^ (2 : ℕ) := by
            rw [hDotSelf]
            field_simp [hsNormSq_ne]
  have hB_sq :
      frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) = 2 * (‖p‖ ^ (2 : ℕ) / nrm2) := by
    -- The two mixed rank-one pieces have equal norm and zero Frobenius pairing.
    have hB1_sq :
        frobeniusDfpFrobeniusNorm B1 ^ (2 : ℕ) = ‖p‖ ^ (2 : ℕ) / nrm2 := by
      calc
        frobeniusDfpFrobeniusNorm B1 ^ (2 : ℕ) = inner ℝ B1 B1 := by
              exact frobeniusNorm_sq_eq_matrixInner_self_local B1
        _ = (nrm2⁻¹) ^ (2 : ℕ) * (dotProduct sTilde sTilde * dotProduct p p) := by
              simp [B1, pow_two, matrixInner_smul_left_right_local,
                matrixInner_vecMulVec_vecMulVec_local]
        _ = ‖p‖ ^ (2 : ℕ) / nrm2 := by
              rw [hDotSelf, hpNormSq]
              field_simp [hsNormSq_ne]
    have hB2_sq :
        frobeniusDfpFrobeniusNorm B2 ^ (2 : ℕ) = ‖p‖ ^ (2 : ℕ) / nrm2 := by
      calc
        frobeniusDfpFrobeniusNorm B2 ^ (2 : ℕ) = inner ℝ B2 B2 := by
              exact frobeniusNorm_sq_eq_matrixInner_self_local B2
        _ = (nrm2⁻¹) ^ (2 : ℕ) * (dotProduct p p * dotProduct sTilde sTilde) := by
              simp [B2, pow_two, matrixInner_smul_left_right_local,
                matrixInner_vecMulVec_vecMulVec_local]
        _ = ‖p‖ ^ (2 : ℕ) / nrm2 := by
              rw [hDotSelf, hpNormSq]
              field_simp [hsNormSq_ne]
    have hOrth : inner ℝ B1 B2 = 0 := hB1B2
    calc
      frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) = frobeniusDfpFrobeniusNorm B1 ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm B2 ^ (2 : ℕ) := by
            simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local B1 B2 hOrth
      _ = 2 * (‖p‖ ^ (2 : ℕ) / nrm2) := by
            rw [hB1_sq, hB2_sq]
            ring
  have hC_sq :
      frobeniusDfpFrobeniusNorm C ^ (2 : ℕ) = ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
    calc
      frobeniusDfpFrobeniusNorm C ^ (2 : ℕ) = inner ℝ C C := by
            exact frobeniusNorm_sq_eq_matrixInner_self_local C
      _ =
        (((1 + lam) * nrm2)⁻¹) ^ (2 : ℕ) * (dotProduct p p) ^ (2 : ℕ) := by
            simp [C, pow_two, matrixInner_smul_left_right_local,
              matrixInner_vecMulVec_vecMulVec_local]
      _ = ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
            rw [hpNormSq]
            field_simp [hsNormSq_ne, hlam.ne']
  have hA_BC : inner ℝ A (B1 + B2 + C) = 0 := by
    -- The `s̃ s̃ᵀ` block is orthogonal to the full mixed-plus-tail remainder.
    rw [matrixInner_add_right_local, matrixInner_add_right_local, hAB1, hAB2, hAC]
    ring
  have hBC : inner ℝ (B1 + B2) C = 0 := by
    -- The mixed part is orthogonal to the pure `p pᵀ` tail.
    rw [matrixInner_add_left_local, hB1C, hB2C]
    ring
  have hMainSplit :
      frobeniusDfpFrobeniusNorm (A + (B1 + B2 + C)) ^ (2 : ℕ) =
        frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) := by
    simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local A (B1 + B2 + C) hA_BC
  have hTailSplit :
      frobeniusDfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) =
        frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm C ^ (2 : ℕ) := by
    simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local (B1 + B2) C hBC
  have hAssoc : T = A + (B1 + B2 + C) := by
    rw [hTdecomp]
    abel_nf
  calc
    frobeniusDfpFrobeniusNorm T ^ (2 : ℕ) = frobeniusDfpFrobeniusNorm (A + (B1 + B2 + C)) ^ (2 : ℕ) := by
          rw [hAssoc]
    _ = frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) := hMainSplit
    _ =
        frobeniusDfpFrobeniusNorm A ^ (2 : ℕ) +
          (frobeniusDfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) + frobeniusDfpFrobeniusNorm C ^ (2 : ℕ)) := by
          rw [hTailSplit]
    _ = lam ^ (2 : ℕ) + 2 * (‖p‖ ^ (2 : ℕ) / nrm2) +
          ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
          rw [hA_sq, hB_sq, hC_sq]
          ring
-/

/-- Helper for Chapter05 Lemma 5.4.19: the scalar expression from the orthogonal secant-tail
decomposition is bounded by `4 * βk^2` once `λ^2 + u ≤ βk^2` and the quartic term is absorbed
back into `u`. -/
theorem normalizedSecantTailScalarBound_local
    {βk lam u : ℝ}
    (hCombined : lam ^ (2 : ℕ) + u ≤ βk ^ (2 : ℕ))
    (hQuarticLe : u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) ≤ u) :
    lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) ≤ 4 * βk ^ (2 : ℕ) := by
  have hlamSq_nonneg : 0 ≤ lam ^ (2 : ℕ) := by
    positivity
  have hu_le_betaSq : u ≤ βk ^ (2 : ℕ) := by
    nlinarith
  calc
    lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ)
        ≤ lam ^ (2 : ℕ) + 2 * u + u := by
            nlinarith [hQuarticLe]
    _ = (lam ^ (2 : ℕ) + u) + 2 * u := by
          ring
    _ ≤ βk ^ (2 : ℕ) + 2 * u := by
          gcongr
    _ ≤ βk ^ (2 : ℕ) + 2 * (βk ^ (2 : ℕ)) := by
          gcongr
    _ ≤ 4 * βk ^ (2 : ℕ) := by
          nlinarith [sq_nonneg βk]

/-- Helper for Chapter05 Lemma 5.4.19: on real Euclidean space, `dotProduct u v` is the inner
product `inner ℝ v u`. -/
lemma dotProduct_eq_inner_rev_local
    (u v : Point) :
    dotProduct u v = inner ℝ v u := by
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

/-- Helper for Chapter05 Lemma 5.4.19: on the one-third secant surface, the exact normalized
secant tail is already `O(βk)` with the sharp universal constant `2`. -/
theorem normalizedSecantTail_le_two_beta_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hCurv : 0 < dotProduct sTilde yTilde) :
    frobeniusDfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      2 * βk := by
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  set lam : ℝ := dotProduct sTilde yTilde / nrm2 - 1
  set p : Point := yTilde - (1 + lam) • sTilde
  set u : ℝ := ‖p‖ ^ (2 : ℕ) / nrm2
  have hsNormSq_pos : 0 < nrm2 := by
    -- The step norm squared is positive because the weighted step is nonzero.
    exact pow_pos (norm_pos_iff.mpr hsTilde) 2
  have hsNormSq_ne : nrm2 ≠ 0 := hsNormSq_pos.ne'
  have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
    -- Normalize the self-pairing once so the orthogonal decomposition uses the Euclidean square.
    simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hLamPlusOne :
      1 + lam = dotProduct sTilde yTilde / nrm2 := by
    simp [lam]
  have hlam_pos : 0 < 1 + lam := by
    rw [hLamPlusOne]
    exact div_pos hCurv hsNormSq_pos
  have hpOrth : dotProduct p sTilde = 0 := by
    have hScale :
        (1 + lam) * nrm2 = dotProduct sTilde yTilde := by
      rw [hLamPlusOne]
      field_simp [hsNormSq_ne]
    calc
      dotProduct p sTilde
          = dotProduct yTilde sTilde - (1 + lam) * dotProduct sTilde sTilde := by
              simp [p, dotProduct_sub, dotProduct_smul]
      _ = dotProduct sTilde yTilde - (1 + lam) * nrm2 := by
            rw [dotProduct_comm, hDotSelf]
      _ = 0 := by simpa [hScale]
  have hyDecomp : yTilde = (1 + lam) • sTilde + p := by
    -- Repackage the secant into its `s̃`-component plus an orthogonal remainder.
    simp [p, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hResidualDecomp : yTilde - sTilde = lam • sTilde + p := by
    -- Subtract the original step once so the residual keeps the same orthogonal split.
    rw [hyDecomp]
    ext i
    simp [sub_eq_add_neg]
    ring
  have hResidualInner : inner ℝ (lam • sTilde) p = 0 := by
    have hpOrth' : dotProduct sTilde p = 0 := by
      simpa [dotProduct_comm] using hpOrth
    rw [← dotProduct_eq_inner_rev_local]
    calc
      dotProduct p (lam • sTilde) = lam * dotProduct p sTilde := by
            simp [dotProduct_smul]
      _ = lam * dotProduct sTilde p := by rw [dotProduct_comm]
      _ = 0 := by simp [hpOrth']
  have hResidualSq :
      ‖yTilde - sTilde‖ ^ (2 : ℕ) = ‖lam • sTilde‖ ^ (2 : ℕ) + ‖p‖ ^ (2 : ℕ) := by
    -- Orthogonality turns the residual decomposition into an exact Pythagorean identity.
    rw [hResidualDecomp]
    simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hResidualInner
  have hResidualSqBound :
      ‖yTilde - sTilde‖ ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) * nrm2 := by
    have hLeftNonneg : 0 ≤ ‖yTilde - sTilde‖ := norm_nonneg _
    have hRightNonneg : 0 ≤ βk * ‖sTilde‖ := mul_nonneg hβk.1 (norm_nonneg _)
    have hSqBound :
        ‖yTilde - sTilde‖ * ‖yTilde - sTilde‖ ≤ (βk * ‖sTilde‖) * (βk * ‖sTilde‖) := by
      exact mul_le_mul hres hres hLeftNonneg hRightNonneg
    simpa [nrm2, pow_two, mul_assoc, mul_left_comm, mul_comm] using hSqBound
  have hLamNormSq :
      ‖lam • sTilde‖ ^ (2 : ℕ) = lam ^ (2 : ℕ) * nrm2 := by
    calc
      ‖lam • sTilde‖ ^ (2 : ℕ) = (|lam| * ‖sTilde‖) ^ (2 : ℕ) := by
            rw [norm_smul, Real.norm_eq_abs]
      _ = lam ^ (2 : ℕ) * nrm2 := by
            dsimp [nrm2]
            nlinarith [sq_abs lam]
  have hCombinedScaled :
      lam ^ (2 : ℕ) * nrm2 + ‖p‖ ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) * nrm2 := by
    calc
      lam ^ (2 : ℕ) * nrm2 + ‖p‖ ^ (2 : ℕ)
          = ‖lam • sTilde‖ ^ (2 : ℕ) + ‖p‖ ^ (2 : ℕ) := by
              rw [hLamNormSq]
      _ = ‖yTilde - sTilde‖ ^ (2 : ℕ) := by
            rw [hResidualSq]
      _ ≤ βk ^ (2 : ℕ) * nrm2 := hResidualSqBound
  have hCombined :
      lam ^ (2 : ℕ) + u ≤ βk ^ (2 : ℕ) := by
    have hScaledEq :
        (lam ^ (2 : ℕ) + u) * nrm2 = lam ^ (2 : ℕ) * nrm2 + ‖p‖ ^ (2 : ℕ) := by
      dsimp [u]
      field_simp [hsNormSq_ne]
    have hScaled :
        (lam ^ (2 : ℕ) + u) * nrm2 ≤ βk ^ (2 : ℕ) * nrm2 := by
      calc
        (lam ^ (2 : ℕ) + u) * nrm2 = lam ^ (2 : ℕ) * nrm2 + ‖p‖ ^ (2 : ℕ) := hScaledEq
        _ ≤ βk ^ (2 : ℕ) * nrm2 := hCombinedScaled
    nlinarith [hScaled, hsNormSq_pos]
  have hLamSqLe : lam ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) := by
    nlinarith [hCombined]
  have hLamAbsLe : |lam| ≤ βk := by
    by_cases hlam_nonneg : 0 ≤ lam
    · rw [abs_of_nonneg hlam_nonneg]
      nlinarith [hLamSqLe, hβk.1]
    · have hlam_nonpos : lam ≤ 0 := le_of_not_ge hlam_nonneg
      rw [abs_of_nonpos hlam_nonpos]
      nlinarith [hLamSqLe, hβk.1]
  have hBetaLeOneMinus : βk ≤ 1 - βk := by
    nlinarith [hβk.2]
  have hBetaLeOnePlus : βk ≤ 1 + lam := by
    have hLamLower : -βk ≤ lam := by
      exact (abs_le.mp hLamAbsLe).1
    have hOneMinusLe : 1 - βk ≤ 1 + lam := by
      linarith
    exact le_trans hBetaLeOneMinus hOneMinusLe
  have hu_nonneg : 0 ≤ u := by
    exact div_nonneg (sq_nonneg ‖p‖) (le_of_lt hsNormSq_pos)
  have hu_le_betaSq : u ≤ βk ^ (2 : ℕ) := by
    nlinarith [hCombined]
  have hBetaSqLe : βk ^ (2 : ℕ) ≤ (1 + lam) ^ (2 : ℕ) := by
    nlinarith [hβk.1, hBetaLeOnePlus]
  have hu_le_onePlusSq : u ≤ (1 + lam) ^ (2 : ℕ) := by
    exact le_trans hu_le_betaSq hBetaSqLe
  have hQuarticLe : u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) ≤ u := by
    have hDenPos : 0 < (1 + lam) ^ (2 : ℕ) := by
      positivity
    exact (div_le_iff₀ hDenPos).2 <| by
      calc
        u ^ (2 : ℕ) ≤ u * (1 + lam) ^ (2 : ℕ) := by
              simpa [pow_two] using mul_le_mul_of_nonneg_left hu_le_onePlusSq hu_nonneg
        _ = u * ((1 + lam) ^ (2 : ℕ)) := by ring
  have hTailSq :
      frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ) =
        lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) := by
    -- Rewrite the exact normalized tail through the orthogonal square identity.
    have hRaw :=
      normalizedSecantTail_orthogonalSquare_local
        hsTilde
        hpOrth
        hlam_pos
    calc
      frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ)
          =
        lam ^ (2 : ℕ) + 2 * (‖p‖ ^ (2 : ℕ) / nrm2) +
          ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
            simpa [nrm2, hyDecomp] using hRaw
      _ = lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) := by
            dsimp [u]
            field_simp [hsNormSq_ne]
  have hTailSqLe :
      frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ) ≤
        4 * βk ^ (2 : ℕ) := by
    calc
      frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ)
          = lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) := hTailSq
      _ ≤ 4 * βk ^ (2 : ℕ) :=
        normalizedSecantTailScalarBound_local hCombined hQuarticLe
  have hTailNonneg :
      0 ≤
        frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
    exact norm_nonneg _
  nlinarith [hTailSqLe, hβk.1]

/-- Helper for Chapter05 Lemma 5.4.19: on the one-third secant surface, the exact normalized
secant tail is already `O(βk)` with the coarse universal constant `5`. -/
theorem normalizedSecantTail_le_five_beta_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hCurv : 0 < dotProduct sTilde yTilde) :
    frobeniusDfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      5 * βk := by
  -- Spend the sharp `2 * βk` tail estimate first, then enlarge the coefficient once.
  have hTwoBeta :
      frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
        2 * βk := by
    exact normalizedSecantTail_le_two_beta_local hβk hres hsTilde hCurv
  calc
    frobeniusDfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      2 * βk := hTwoBeta
    _ ≤ 5 * βk := by
          nlinarith [hβk.1]

/-- Helper for Chapter05 Lemma 5.4.19: the exact normalized secant tail already has an additive
`O(σk)` bound on the published local sigma surface. -/
theorem weightedStageNormalizedSecantTailSigmaBound_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    let σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    frobeniusDfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  set σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
  rcases weightedSecantRelativeBoundOnBallLocal h A k hρ hβ hxk hxk1 with
    ⟨hRes, hβIcc⟩
  rcases weightedCurvatureDenominatorsLocal h A k hρ hβ hxk hxk1 with
    ⟨hsTilde, hCurv, _hSecantNe, _hQuad⟩
  have hResTilde : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
    -- Freeze the local weighted secant residual estimate once before packaging to `σk`.
    simpa [sTilde, yTilde, βk] using hRes
  have hCurvTilde : 0 < dotProduct sTilde yTilde := by
    -- Keep the positive secant curvature in the weighted coordinates explicit for the tail bound.
    simpa [sTilde, yTilde] using hCurv
  have hTail :
      frobeniusDfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
        5 * βk := by
    -- Spend the coarse `5 * βk` normalized-tail theorem on the actual weighted secant pair.
    simpa [βk] using
      normalizedSecantTail_le_five_beta_local
        hβIcc
        hResTilde
        hsTilde
        hCurvTilde
  have hBetaPkg :
      βk ≤ (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) * σk ∧
        0 < ‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1 ∧
        0 < (5 / 2 : ℝ) * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) := by
    -- Replace the exact local coefficient `βk` by the fixed sigma multiplier once at the end.
    simpa [Gstar, S, σk, βk] using betaBoundBySigmaMultiplier_local h A k
  calc
    frobeniusDfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      5 * βk := hTail
    _ ≤ 5 * ((‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) * σk) := by
          gcongr
          exact hBetaPkg.1
    _ = (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          ring

/-- Helper for Chapter05 Lemma 5.4.19: the exact left orthogonal projector onto `s⊥` is
Frobenius-contractive on every matrix. -/
theorem stepOrthogonalProjector_mul_le_self_local
    {s : Point}
    (hs : s ≠ 0)
    (M : MatrixN) :
    frobeniusDfpFrobeniusNorm
        (((1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) * M) ≤
      frobeniusDfpFrobeniusNorm M := by
  let P : MatrixN := (1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
  have hDotSelf : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
    -- Normalize the self-pairing once so the projector coefficient matches the source theorem.
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq s).symm
  have hPsymm : P.transpose = P := by
    -- The orthogonal projector onto `s⊥` is symmetric, so transpose moves it to the right.
    simp [P, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hTranspose :
      frobeniusDfpFrobeniusNorm (P * M) = frobeniusDfpFrobeniusNorm (M.transpose * P) := by
    -- Move the left projector to the right-projector surface by one Frobenius-transpose rewrite.
    calc
      frobeniusDfpFrobeniusNorm (P * M) = frobeniusDfpFrobeniusNorm ((P * M).transpose) := by
            simpa [frobeniusDfpFrobeniusNorm] using (Matrix.frobenius_norm_transpose (P * M)).symm
      _ = frobeniusDfpFrobeniusNorm (M.transpose * P.transpose) := by
            simp [frobeniusDfpFrobeniusNorm, Matrix.transpose_mul]
      _ = frobeniusDfpFrobeniusNorm (M.transpose * P) := by
            rw [hPsymm]
  have hProj :
      frobeniusDfpFrobeniusNorm (M.transpose * P) ≤
        Real.sqrt
            (1 -
                (‖Matrix.toEuclideanLin M.transpose s‖ /
                    (frobeniusDfpFrobeniusNorm M.transpose * ‖s‖)) ^ (2 : ℕ)) *
            frobeniusDfpFrobeniusNorm M.transpose := by
    -- Apply the existing right-projector contraction theorem at the exact `β = 0` self-secant
    -- specialization, with `E = Mᵀ`.
    simpa [P, frobeniusDfpFrobeniusNorm, hDotSelf] using
      (frobenius_rightMul_rankOneProjector_le
        (1 : MatrixN)
        Matrix.isSymm_one
        (by simpa)
        0
        (by norm_num)
        s
        s
        (by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])
        (by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hs)
        M.transpose)
  have hThetaIcc :
      ‖Matrix.toEuclideanLin M.transpose s‖ /
          (frobeniusDfpFrobeniusNorm M.transpose * ‖s‖) ∈ Set.Icc (0 : ℝ) 1 := by
    -- The normalized Frobenius angle stays in `[0, 1]`, so the square-root prefactor is at most
    -- `1`.
    simpa [frobeniusDfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc M.transpose s
  let θ : ℝ :=
    ‖Matrix.toEuclideanLin M.transpose s‖ / (frobeniusDfpFrobeniusNorm M.transpose * ‖s‖)
  have hSqrtLe : Real.sqrt (1 - θ ^ (2 : ℕ)) ≤ 1 := by
    have hArgNonneg : 0 ≤ 1 - θ ^ (2 : ℕ) := by
      nlinarith [hThetaIcc.1, hThetaIcc.2]
    have hArgLe : 1 - θ ^ (2 : ℕ) ≤ 1 := by
      nlinarith [sq_nonneg θ]
    have hSq : (Real.sqrt (1 - θ ^ (2 : ℕ))) ^ (2 : ℕ) = 1 - θ ^ (2 : ℕ) := by
      simpa [pow_two] using Real.sq_sqrt hArgNonneg
    nlinarith [Real.sqrt_nonneg (1 - θ ^ (2 : ℕ)), hSq, hArgLe]
  have hNormTranspose : frobeniusDfpFrobeniusNorm M.transpose = frobeniusDfpFrobeniusNorm M := by
    -- Frobenius norm is transpose-invariant, so the right-projector estimate returns to `M`.
    simpa [frobeniusDfpFrobeniusNorm] using (Matrix.frobenius_norm_transpose M)
  have hMulLe :
      Real.sqrt (1 - θ ^ (2 : ℕ)) * frobeniusDfpFrobeniusNorm M.transpose ≤
        frobeniusDfpFrobeniusNorm M.transpose := by
    -- After bounding the square-root prefactor by `1`, multiply once by the nonnegative norm.
    have hScaled :
        Real.sqrt (1 - θ ^ (2 : ℕ)) * frobeniusDfpFrobeniusNorm M.transpose ≤
          1 * frobeniusDfpFrobeniusNorm M.transpose := by
      exact mul_le_mul_of_nonneg_right hSqrtLe (norm_nonneg (M.transpose))
    simpa using hScaled
  calc
    frobeniusDfpFrobeniusNorm (P * M) = frobeniusDfpFrobeniusNorm (M.transpose * P) := hTranspose
    _ ≤ Real.sqrt (1 - θ ^ (2 : ℕ)) * frobeniusDfpFrobeniusNorm M.transpose := by
          simpa [θ] using hProj
    _ ≤ frobeniusDfpFrobeniusNorm M.transpose := hMulLe
    _ = frobeniusDfpFrobeniusNorm M := hNormTranspose

/-- Helper for Chapter05 Lemma 5.4.19: subtracting the exact normalized secant tail rewrites the
frozen active-stage defect to the exact self-secant defect, so the remainder no longer depends
on `ỹ`. -/
theorem bfgsTailSubtractedDefect_eq_selfSecantDefect_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0)
    (hsTilde : sTilde ≠ 0) :
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    let nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde) =
      bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
  dsimp
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
    -- The self-secant denominator is exactly the Euclidean squared norm.
    simpa [dotProduct, nrm2, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  -- Route correction: cancel the exact normalized secant tail first, so the remainder lives on
  -- the self-secant slice with no surviving `ỹ`.
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde)
        =
      (Btilde + (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          q⁻¹ • Matrix.vecMulVec a a) - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
            rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtilde sTilde yTilde]
            simp [a, q]
    _ = Btilde + nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde - q⁻¹ • Matrix.vecMulVec a a - 1 := by
          abel_nf
    _ = bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
          rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtilde sTilde sTilde]
          simp [a, q, hDotSelf, hq]

/-- Helper for Chapter05 Lemma 5.4.19: the exact self-secant defect is already one left
step-projector acting on the orthogonal core `E * (1 - ‖s̃‖⁻² s̃ s̃ᵀ)`. -/
theorem bfgsSelfSecantDefect_eq_exactStepProjector_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde : Point)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0)
    (hsTilde : sTilde ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    let P : MatrixN := 1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
    bfgsHessianUpdate Btilde sTilde sTilde - 1 =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  set P : MatrixN := 1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  have hsNormSq_ne : ‖sTilde‖ ^ (2 : ℕ) ≠ 0 := by
    -- The exact projector coefficient uses `‖s̃‖⁻²`, so keep that denominator nonzero once.
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hsTilde)
  have hDotSelf : dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    -- The orthogonal projector denominator is the Euclidean squared norm of `s̃`.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hCompact :
      bfgsHessianUpdate Btilde sTilde sTilde =
        (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * Btilde * P +
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde := by
    -- Rewrite the exact self-secant BFGS stage to the compact projector form before isolating
    -- the current defect `E = B̃ - 1`.
    simpa [a, q, P, hDotSelf] using
      bfgsHessianUpdate_eq_compactProjectorBase_local Btilde hBtilde sTilde sTilde hq
  have hProjectorLeft :
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * P = P := by
    -- The left rank-one projector acts trivially on `P` because `s̃ᵀ P = 0`.
    have hVecMulP : Matrix.vecMul sTilde P = 0 := by
      ext j
      simp [P, Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_vecMulVec, hDotSelf]
      field_simp [hsNormSq_ne]
      ring
    have hRankOneMulP : Matrix.vecMulVec a sTilde * P = 0 := by
      rw [Matrix.vecMulVec_mul]
      simp [hVecMulP]
    simp [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hRankOneMulP]
  have hExpand :
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * Btilde * P =
        (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) +
          (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * P := by
    -- Split `B̃ = E + 1` once so only the exact orthogonal core keeps the current defect.
    calc
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * Btilde * P
          = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (Btilde * P) := by
              rw [Matrix.mul_assoc]
      _ = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * ((E + 1) * P) := by
            simp [E]
      _ = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P + P) := by
            simp [Matrix.add_mul]
      _ = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) +
            (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * P := by
            simp [Matrix.mul_add]
  have hProjectorPlusTail :
      P + (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde = 1 := by
    -- The exact orthogonal projector plus the removed secant tail is the identity.
    simp [P]
  -- After the compact-projector rewrite, only the exact orthogonal core survives.
  calc
    bfgsHessianUpdate Btilde sTilde sTilde - 1
        =
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * Btilde * P +
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) - 1 := by
            rw [hCompact]
    _ =
      (((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) +
          (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * P) +
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) - 1 := by
            rw [hExpand]
    _ =
      (((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) + P) +
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) - 1 := by
            rw [hProjectorLeft]
    _ = ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) +
          (P + (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) - 1 := by
          abel_nf
    _ = ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) + 1) - 1 := by
          rw [hProjectorPlusTail]
    _ = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * P) := by
          abel_nf

/-- Helper for Chapter05 Lemma 5.4.19: after subtracting the exact normalized secant tail, the
remaining matrix collapses to one exact step-projector acting on the exact orthogonal core
`E * (1 - ‖s̃‖⁻² s̃ s̃ᵀ)`. -/
theorem tailSubtractedProjectorRemainder_eq_exactStepProjector_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0)
    (hsTilde : sTilde ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    let projectedResidual : Point := Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)
    (((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
        (((q⁻¹ - (‖sTilde‖ ^ (2 : ℕ))⁻¹) : ℝ) •
          Matrix.vecMulVec sTilde projectedResidual)) =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) *
        (E * (1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) := by
  dsimp
  -- Both surfaces are already identified with the same tail-subtracted defect, so close the
  -- bridge by pure transitivity instead of re-expanding the residual bundle.
  calc
    (((1 - (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin Btilde sTilde) sTilde) *
            ((Btilde - 1) *
              (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde)) +
          (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
            Matrix.vecMulVec
              (Matrix.toEuclideanLin (Btilde - 1) sTilde)
              (Matrix.toEuclideanLin
                (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde).transpose
                (yTilde - sTilde))) +
        (((dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹) : ℝ) •
          Matrix.vecMulVec sTilde
            (Matrix.toEuclideanLin
              (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde).transpose
              (yTilde - sTilde))) =
      bfgsHessianUpdate Btilde sTilde yTilde - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
            -- First return the projector remainder to the common tail-subtracted defect.
            symm
            simpa using
              bfgsDefect_sub_normalizedSecantTail_eq_projectorRemainder_local
                Btilde
                hBtilde
                sTilde
                yTilde
                hρ
                hq
                hsTilde
    _ =
      bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
            simpa using
              bfgsTailSubtractedDefect_eq_selfSecantDefect_local
                Btilde
                hBtilde
                sTilde
                yTilde
                hq
                hsTilde
    _ =
      (1 - (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin Btilde sTilde) sTilde) *
        ((Btilde - 1) * (1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) := by
            -- Then rewrite the same self-secant defect to the exact step-projector surface.
            simpa using
              bfgsSelfSecantDefect_eq_exactStepProjector_local
                Btilde
                hBtilde
                sTilde
                hq
                hsTilde

/-- Helper for Chapter05 Lemma 5.4.19: the exact normalized-tail subtraction rewrites the next
weighted BFGS defect directly to the exact step-projector form, so the owner theorem only needs
one remaining multiplicative norm estimate. -/
theorem bfgsDefect_sub_normalizedSecantTail_eq_exactStepProjector_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0)
    (hsTilde : sTilde ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) *
        (E * (1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  -- First rewrite the tail-subtracted defect to the exact self-secant slice, then replace that
  -- self-secant defect by its exact step-projector form.
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)
        = bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
            simpa using
              bfgsTailSubtractedDefect_eq_selfSecantDefect_local
                Btilde
                hBtilde
                sTilde
                yTilde
                hq
                hsTilde
    _ =
      (1 - (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin Btilde sTilde) sTilde) *
        ((Btilde - 1) * (1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) := by
            simpa using
              bfgsSelfSecantDefect_eq_exactStepProjector_local
                Btilde
                hBtilde
                sTilde
                hq
                hsTilde

/-- Helper for Chapter05 Lemma 5.4.19: the exact step-projector remainder has the same
Frobenius norm after transposing to the right-projector surface `P * E * (1 - q⁻¹ s aᵀ)`. -/
theorem exactStepProjector_transposeSurface_local
    {E : MatrixN}
    (hE : E.IsSymm)
    (s a : Point) :
    let P : MatrixN := (1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
    let q : ℝ := dotProduct s a
    frobeniusDfpFrobeniusNorm
        ((1 - q⁻¹ • Matrix.vecMulVec a s) * (E * P)) =
      frobeniusDfpFrobeniusNorm
        (P * E * (1 - q⁻¹ • Matrix.vecMulVec s a)) := by
  dsimp
  -- Rewrite the exact step-projector product once by transpose invariance so later bounds can
  -- stay on the right-projector surface.
  calc
    frobeniusDfpFrobeniusNorm
        ((1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec a s) *
          (E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s)))
        =
      frobeniusDfpFrobeniusNorm
        (((1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec a s) *
            (E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s))).transpose) := by
            change
              ‖(1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec a s) *
                  (E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s))‖_F =
                ‖((1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec a s) *
                    (E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s))).transpose‖_F
            exact
              (Matrix.frobenius_norm_transpose
                ((1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec a s) *
                  (E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s)))).symm
    _ =
      frobeniusDfpFrobeniusNorm
        (((1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s).transpose *
            E.transpose) *
          (1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec s a)) := by
            simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
              Matrix.transpose_vecMulVec]
    _ =
      frobeniusDfpFrobeniusNorm
        (((1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) * E) *
          (1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec s a)) := by
            simp [hE.eq]
    _ =
      frobeniusDfpFrobeniusNorm
        ((1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) * E *
          (1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec s a)) := by
            rw [Matrix.mul_assoc]

/-- Helper for Chapter05 Lemma 5.4.19: on the exact self-secant slice, the transpose-side
projector surface is the orthogonal projector core `P * E * P` minus one explicit rank-one
correction built from the orthogonal part of `a = B̃ s̃`. -/
private theorem exactStepProjector_transposeSurface_eq_orthogonalCore_minus_rankOne_local
    (Btilde : MatrixN)
    (s : Point)
    (hq0 : dotProduct s (Matrix.toEuclideanLin Btilde s) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde s
    let q : ℝ := dotProduct s a
    let P : MatrixN := 1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
    P * E * (1 - q⁻¹ • Matrix.vecMulVec s a) =
      P * E * P -
        q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) (Matrix.toEuclideanLin P a) := by
  dsimp
  by_cases hs : s = 0
  · subst hs
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde s
  set q : ℝ := dotProduct s a
  set P : MatrixN := 1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
  have hsNormPos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hq : q ≠ 0 := by
    simpa [q, a] using hq0
  have hDotSelf : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq s).symm
  have hPs : Matrix.toEuclideanLin P s = 0 := by
    -- The frozen matrix `P` is the exact orthogonal projector onto `s⊥`.
    ext i
    simp [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hDotSelf]
    field_simp [hsNormPos.ne']
    ring_nf
  have hEs : Matrix.toEuclideanLin E s = a - s := by
    -- Re-express the current defect action as the weighted model action minus the step.
    simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  have hPEs : Matrix.toEuclideanLin (P * E) s = Matrix.toEuclideanLin P a := by
    -- The projector kills the step component, so only the orthogonal part of `a` survives.
    calc
      Matrix.toEuclideanLin (P * E) s = Matrix.toEuclideanLin P (Matrix.toEuclideanLin E s) := by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
      _ = Matrix.toEuclideanLin P (a - s) := by rw [hEs]
      _ = Matrix.toEuclideanLin P a := by
            rw [LinearMap.map_sub, hPs, sub_zero]
  have hPEsVec : (P * E).mulVec s.ofLp = (Matrix.toEuclideanLin P a).ofLp := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hPEs
  have hPaDecomp :
      a = (dotProduct s a / ‖s‖ ^ (2 : ℕ)) • s + Matrix.toEuclideanLin P a := by
    -- Split `a` into its component along `s` and its orthogonal projector image.
    have hPaProj :
        Matrix.toEuclideanLin P a = a - (q / ‖s‖ ^ (2 : ℕ)) • s := by
      calc
        Matrix.toEuclideanLin P a
            = a - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.toEuclideanLin (Matrix.vecMulVec s s) a := by
                simp [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
                  Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = a - (‖s‖ ^ (2 : ℕ))⁻¹ • ((dotProduct s a) • s) := by
              rw [toEuclideanLin_vecMulVec_apply_local]
        _ = a - (((‖s‖ ^ (2 : ℕ))⁻¹ * q) • s) := by
              simp [q, smul_smul]
        _ = a - (q / ‖s‖ ^ (2 : ℕ)) • s := by
              congr 1
              rw [div_eq_mul_inv]
              ring
    rw [hPaProj]
    have hcancel : (q / ‖s‖ ^ (2 : ℕ)) • s + (a - (q / ‖s‖ ^ (2 : ℕ)) • s) = a := by
      abel_nf
    simpa [q] using hcancel.symm
  have hPEQ :
      P * E * (1 - q⁻¹ • Matrix.vecMulVec s a) =
        P * E - q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) a := by
    -- Expand the right factor once and rewrite the resulting rank-one term through `P * E s`.
    calc
      P * E * (1 - q⁻¹ • Matrix.vecMulVec s a)
          = P * E - q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin (P * E) s) a := by
              simp [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_vecMulVec]
      _ = P * E - q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) a := by
            rw [hPEs]
  have hPEP :
      P * E * P =
        P * E - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) s := by
    -- The same expansion turns the orthogonal-core term into one explicit projector correction.
    calc
      P * E * P = P * E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) := by
            rw [show P = 1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s by rfl]
      _ = P * E - (‖s‖ ^ (2 : ℕ))⁻¹ • (P * E * Matrix.vecMulVec s s) := by
            simp [Matrix.mul_sub, Matrix.mul_smul]
      _ = P * E - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec ((P * E).mulVec s.ofLp) s.ofLp := by
            rw [Matrix.mul_vecMulVec]
      _ = P * E - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) s := by
            rw [hPEsVec]
  have hRankOneSplit :
      q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) a =
        (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) s +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) (Matrix.toEuclideanLin P a) := by
    -- Insert the `s ⊕ s⊥` decomposition of `a` into the remaining rank-one factor.
    ext i j
    have ha_j :
        a j = (q / ‖s‖ ^ (2 : ℕ)) * s j + Matrix.toEuclideanLin P a j := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrArg (fun x : Point ↦ x j) hPaDecomp
    simp [Matrix.vecMulVec_apply, ha_j]
    field_simp [hq, hsNormPos.ne']
  -- After both explicit projector expansions, the common `P * E` term cancels algebraically.
  calc
    P * E * (1 - q⁻¹ • Matrix.vecMulVec s a)
        = P * E - q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) a := hPEQ
    _ =
      P * E -
        ((‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) s +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) (Matrix.toEuclideanLin P a)) := by
            rw [hRankOneSplit]
    _ =
      (P * E - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) s) -
        q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) (Matrix.toEuclideanLin P a) := by
            abel_nf
    _ =
      P * E * P -
        q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin P a) (Matrix.toEuclideanLin P a) := by
            rw [hPEP]

/-- Helper for Chapter05 Lemma 5.4.19: on `0 ≤ t ≤ 1`, the relaxed
`sqrt(1 - (3 / 8) t)` factor absorbs the exact orthogonal-core factor `sqrt(1 - t)` plus the
small linear correction `t / 15`. -/
lemma sqrtOneSub_add_oneFifteenth_le_sqrtOneSubThreeEighth_local
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.sqrt (1 - t) + t / 15 ≤ Real.sqrt (1 - (3 / 8 : ℝ) * t) := by
  have hArgNonneg : 0 ≤ 1 - t := by
    nlinarith
  have hRelaxArgNonneg : 0 ≤ 1 - (3 / 8 : ℝ) * t := by
    nlinarith
  have hRightNonneg : 0 ≤ Real.sqrt (1 - t) + t / 15 := by
    positivity
  have hSqBound :
      (Real.sqrt (1 - t) + t / 15) ^ (2 : ℕ) ≤ 1 - (3 / 8 : ℝ) * t := by
    have hSqrtSq : (Real.sqrt (1 - t)) ^ (2 : ℕ) = 1 - t := by
      rw [show (Real.sqrt (1 - t)) ^ (2 : ℕ) = (Real.sqrt (1 - t)) ^ 2 by rfl, Real.sq_sqrt]
      exact hArgNonneg
    have hSqrtLeOne : Real.sqrt (1 - t) ≤ 1 := by
      refine (Real.sqrt_le_iff).2 ?_
      constructor
      · positivity
      · nlinarith
    nlinarith [hSqrtSq, hSqrtLeOne, ht0, ht1, Real.sqrt_nonneg (1 - t)]
  have hRelaxSq :
      (Real.sqrt (1 - (3 / 8 : ℝ) * t)) ^ (2 : ℕ) = 1 - (3 / 8 : ℝ) * t := by
    rw
      [show (Real.sqrt (1 - (3 / 8 : ℝ) * t)) ^ (2 : ℕ) =
          (Real.sqrt (1 - (3 / 8 : ℝ) * t)) ^ 2 by rfl,
        Real.sq_sqrt]
    exact hRelaxArgNonneg
  have hSqLe :
      (Real.sqrt (1 - t) + t / 15) ^ (2 : ℕ) ≤
        (Real.sqrt (1 - (3 / 8 : ℝ) * t)) ^ (2 : ℕ) := by
    rw [hRelaxSq]
    exact hSqBound
  nlinarith [hSqLe, hRightNonneg, Real.sqrt_nonneg (1 - (3 / 8 : ℝ) * t)]

/-- Helper for Chapter05 Lemma 5.4.19: the exact orthogonal projector onto `s⊥` is
vector-norm contractive. -/
lemma stepOrthogonalProjector_apply_le_self_local
    {s v : Point}
    (hs : s ≠ 0) :
    let P : MatrixN := (1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
    ‖Matrix.toEuclideanLin P v‖ ≤ ‖v‖ := by
  dsimp
  set P : MatrixN := (1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
  let c : ℝ := dotProduct s v / ‖s‖ ^ (2 : ℕ)
  have hsSqPos : 0 < ‖s‖ ^ (2 : ℕ) := by
    positivity
  have hDotSelf : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
    -- Normalize the self-pairing once so the projector coefficient matches the Euclidean square.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq s).symm
  have hApply :
      Matrix.toEuclideanLin P v = v - c • s := by
    -- Expand the exact orthogonal projector on vectors once.
    ext i
    simp [P, c, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
    field_simp [hsSqPos.ne']
  have hOrthDot : dotProduct (Matrix.toEuclideanLin P v) s = 0 := by
    -- The projected vector lies in the orthogonal complement of `s`.
    rw [hApply]
    calc
      dotProduct (v - c • s) s = dotProduct v s - c * dotProduct s s := by
            simp [dotProduct_sub, dotProduct_smul]
      _ = 0 := by
            rw [dotProduct_comm, hDotSelf]
            simp [c]
            field_simp [hsSqPos.ne']
            ring_nf
  have hOrth :
      inner ℝ (Matrix.toEuclideanLin P v) (c • s) = 0 := by
    -- Convert the orthogonality statement back to the real inner product.
    have hOrthSmul : dotProduct (Matrix.toEuclideanLin P v) (c • s) = 0 := by
      rw [dotProduct_smul, hOrthDot]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simpa [dotProduct_comm] using hOrthSmul
  have hDecomp : Matrix.toEuclideanLin P v + c • s = v := by
    -- Add back the removed `s`-component to recover the original vector.
    rw [hApply]
    simp
  have hPythagorean :
      ‖v‖ ^ (2 : ℕ) = ‖Matrix.toEuclideanLin P v‖ ^ (2 : ℕ) + ‖c • s‖ ^ (2 : ℕ) := by
    -- Orthogonality removes the cross term in the norm square of the decomposition.
    calc
      ‖v‖ ^ (2 : ℕ) = ‖Matrix.toEuclideanLin P v + c • s‖ ^ (2 : ℕ) := by rw [hDecomp]
      _ = ‖Matrix.toEuclideanLin P v‖ ^ (2 : ℕ) + ‖c • s‖ ^ (2 : ℕ) := by
            simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hOrth
  have hSqLe : ‖Matrix.toEuclideanLin P v‖ ^ (2 : ℕ) ≤ ‖v‖ ^ (2 : ℕ) := by
    nlinarith [hPythagorean, sq_nonneg ‖c • s‖]
  nlinarith [hSqLe, norm_nonneg (Matrix.toEuclideanLin P v), norm_nonneg v]

/-- Helper for Chapter05 Lemma 5.4.19: a rank-one correction built from a projected error vector
is quadratic in the current weighted defect, so the `1 / 16` tube absorbs one factor of `err`. -/
theorem projectedRankOneCorrection_le_local
    {b s : Point} {q θ err : ℝ}
    (hqPos : 0 < q)
    (hqInvLe : q⁻¹ ≤ (16 / 15 : ℝ) * (‖s‖ ^ (2 : ℕ))⁻¹)
    (hbLe : ‖b‖ ≤ err * θ * ‖s‖)
    (hsPos : 0 < ‖s‖)
    (hErrNonneg : 0 ≤ err)
    (hθNonneg : 0 ≤ θ)
    (hErrSmall : err ≤ (1 / 16 : ℝ)) :
    frobeniusDfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤ (1 / 15 : ℝ) * θ ^ (2 : ℕ) * err := by
  have hRaw :
      frobeniusDfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤ q⁻¹ * (‖b‖ * ‖b‖) := by
    have hScaled :
        q⁻¹ • Matrix.vecMulVec b b = Matrix.vecMulVec ((q⁻¹ : ℝ) • b) b := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_assoc]
    calc
      frobeniusDfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b)
          = frobeniusDfpFrobeniusNorm (Matrix.vecMulVec ((q⁻¹ : ℝ) • b) b) := by
              rw [hScaled]
      _ ≤ ‖(q⁻¹ : ℝ) • b‖ * ‖b‖ := vecMulVec_frobeniusNorm_le_mul_local ((q⁻¹ : ℝ) • b) b
      _ = q⁻¹ * (‖b‖ * ‖b‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hqPos)]
            ring
  have hActionNonneg : 0 ≤ err * θ * ‖s‖ := by
    exact mul_nonneg (mul_nonneg hErrNonneg hθNonneg) (norm_nonneg _)
  have hbSq :
      ‖b‖ * ‖b‖ ≤ (err * θ * ‖s‖) * (err * θ * ‖s‖) := by
    nlinarith [hbLe, norm_nonneg b, hActionNonneg]
  calc
    frobeniusDfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤ q⁻¹ * (‖b‖ * ‖b‖) := hRaw
    _ ≤ q⁻¹ * ((err * θ * ‖s‖) * (err * θ * ‖s‖)) := by
          exact mul_le_mul_of_nonneg_left hbSq (le_of_lt (inv_pos.mpr hqPos))
    _ ≤ ((16 / 15 : ℝ) * (‖s‖ ^ (2 : ℕ))⁻¹) * ((err * θ * ‖s‖) * (err * θ * ‖s‖)) := by
          exact mul_le_mul_of_nonneg_right hqInvLe (mul_nonneg hActionNonneg hActionNonneg)
    _ = (16 / 15 : ℝ) * err ^ (2 : ℕ) * θ ^ (2 : ℕ) := by
          have hsCancel : (‖s‖ ^ (2 : ℕ))⁻¹ * (‖s‖ * ‖s‖) = 1 := by
            field_simp [hsPos.ne']
          calc
            ((16 / 15 : ℝ) * (‖s‖ ^ (2 : ℕ))⁻¹) * ((err * θ * ‖s‖) * (err * θ * ‖s‖))
                = (16 / 15 : ℝ) * ((‖s‖ ^ (2 : ℕ))⁻¹ * (‖s‖ * ‖s‖)) * (err ^ (2 : ℕ) * θ ^ (2 : ℕ)) := by
                    ring
            _ = (16 / 15 : ℝ) * err ^ (2 : ℕ) * θ ^ (2 : ℕ) := by
                  rw [hsCancel]
                  ring
    _ ≤ (1 / 15 : ℝ) * θ ^ (2 : ℕ) * err := by
          have hErrSqLe : err ^ (2 : ℕ) ≤ err / 16 := by
            nlinarith [hErrSmall, hErrNonneg]
          nlinarith [hErrSqLe, sq_nonneg θ]

theorem tailSubtractedExactDefectBound_local
    {βk : ℝ} {Btilde : MatrixN} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hBtilde : Btilde.IsSymm)
    (hsTilde : sTilde ≠ 0)
    (hρ : 0 < dotProduct sTilde yTilde)
    (hBtildePos : Btilde.PosDef)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hErrSmall : frobeniusDfpFrobeniusNorm (Btilde - 1) ≤ (1 / 16 : ℝ)) :
    let E : MatrixN := Btilde - 1
    frobeniusDfpFrobeniusNorm
        (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) ≤
      (Real.sqrt (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) * frobeniusDfpFrobeniusNorm E := by
  -- Route correction: rewrite the exact step-projector surface to `P * E * P - q⁻¹ bbᵀ`, then
  -- bound the orthogonal core and the explicit rank-one correction separately.
  dsimp
  set E : MatrixN := Btilde - 1
  set aVec : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde aVec
  set P : MatrixN := 1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  set b : Point := Matrix.toEuclideanLin P aVec
  set θExact : ℝ := dfpErrorAngle (1 : MatrixN) Btilde sTilde
  set err : ℝ := frobeniusDfpFrobeniusNorm (Btilde - 1)
  have hErrNonneg : 0 ≤ err := by
    exact norm_nonneg _
  have hThetaIcc : θExact ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [θExact] using dfpErrorAngle_mem_Icc_local (1 : MatrixN) Btilde sTilde
  have hThetaLe : θExact ≤ 1 := hThetaIcc.2
  have hThetaSqLe : θExact ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hThetaIcc.1, hThetaIcc.2]
  have hsNormPos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
  have hsNormSqPos : 0 < ‖sTilde‖ ^ (2 : ℕ) := by
    positivity
  have hsNormSqNe : ‖sTilde‖ ^ (2 : ℕ) ≠ 0 := hsNormSqPos.ne'
  have hDotSelf : dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hEsymm : E.IsSymm := by
    simpa [E] using hBtilde.sub Matrix.isSymm_one
  have hErrorApply :
      Matrix.toEuclideanLin E sTilde = aVec - sTilde := by
    simpa [E, aVec, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  have hStepProjectorZero :
      Matrix.toEuclideanLin P sTilde = 0 := by
    ext i
    simp [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hDotSelf]
    field_simp [hsNormSqNe]
    ring
  have hProjectedError :
      b = Matrix.toEuclideanLin P (Matrix.toEuclideanLin E sTilde) := by
    rw [hErrorApply]
    simp [b, LinearMap.map_sub, hStepProjectorZero]
  have hAngleRatio :
      err * θExact = ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
    simpa [θExact, err, E, frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using
      weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
        (1 : MatrixN)
        Btilde
        sTilde
  have hErrorActionEq :
      ‖Matrix.toEuclideanLin E sTilde‖ = err * θExact * ‖sTilde‖ := by
    calc
      ‖Matrix.toEuclideanLin E sTilde‖ =
          (‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖) * ‖sTilde‖ := by
            field_simp [hsNormPos.ne']
      _ = (err * θExact) * ‖sTilde‖ := by rw [← hAngleRatio]
      _ = err * θExact * ‖sTilde‖ := by ring
  have hErrorActionLe :
      ‖Matrix.toEuclideanLin E sTilde‖ ≤ (1 / 16 : ℝ) * ‖sTilde‖ := by
    have hCoeff : err * θExact ≤ (1 / 16 : ℝ) := by
      nlinarith [hErrSmall, hThetaIcc.1, hThetaLe]
    calc
      ‖Matrix.toEuclideanLin E sTilde‖ = err * θExact * ‖sTilde‖ := hErrorActionEq
      _ ≤ (1 / 16 : ℝ) * ‖sTilde‖ := by
            exact mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)
  have hExactProjector :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) =
        (1 - q⁻¹ • Matrix.vecMulVec aVec sTilde) * (E * P) := by
    calc
      bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)
          = bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
              simpa using
                bfgsTailSubtractedDefect_eq_selfSecantDefect_local
                  Btilde
                  hBtilde
                  sTilde
                  yTilde
                  hQuadraticPos.ne'
                  hsTilde
      _ = (1 - q⁻¹ • Matrix.vecMulVec aVec sTilde) * (E * P) := by
            simpa [E, aVec, q, P] using
              bfgsSelfSecantDefect_eq_exactStepProjector_local
                Btilde
                hBtilde
                sTilde
                hQuadraticPos.ne'
                hsTilde
  have hOrthogonalCoreSurface :
      P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde aVec) =
        P * E * P - q⁻¹ • Matrix.vecMulVec b b := by
      simpa [E, aVec, q, P, b] using
        exactStepProjector_transposeSurface_eq_orthogonalCore_minus_rankOne_local
          Btilde
          sTilde
          hQuadraticPos.ne'
  have hRightProjector :
      frobeniusDfpFrobeniusNorm (E * P) ≤
        Real.sqrt (1 - θExact ^ (2 : ℕ)) * err := by
    have hRaw :
        frobeniusDfpFrobeniusNorm (E * P) ≤
          Real.sqrt
              (1 -
                (‖Matrix.toEuclideanLin E sTilde‖ /
                    (frobeniusDfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) *
            frobeniusDfpFrobeniusNorm E := by
      simpa [P, frobeniusDfpFrobeniusNorm, hDotSelf] using
        (frobenius_rightMul_rankOneProjector_le
          (M := (1 : MatrixN))
          (hM := Matrix.isSymm_one)
          (hMdet := by simpa)
          (β := 0)
          (hβ := by norm_num)
          (s := sTilde)
          (y := sTilde)
          (hres := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])
          (hMs := by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hsTilde)
          (E := E))
    have hRatioEq :
        ‖Matrix.toEuclideanLin E sTilde‖ / (frobeniusDfpFrobeniusNorm E * ‖sTilde‖) = θExact := by
      simpa [θExact, err, E, frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using
        stageRatio_eq_dfpErrorAngle_local (1 : MatrixN) Btilde sTilde
    simpa [err, hRatioEq] using hRaw
  have hOrthogonalCore :
      frobeniusDfpFrobeniusNorm (P * E * P) ≤
        Real.sqrt (1 - θExact ^ (2 : ℕ)) * err := by
    calc
      frobeniusDfpFrobeniusNorm (P * E * P) = frobeniusDfpFrobeniusNorm (P * (E * P)) := by
            rw [Matrix.mul_assoc]
      _ ≤ frobeniusDfpFrobeniusNorm (E * P) := by
            simpa [P] using
              stepOrthogonalProjector_mul_le_self_local
                (s := sTilde)
                hsTilde
                (E * P)
      _ ≤ Real.sqrt (1 - θExact ^ (2 : ℕ)) * err := hRightProjector
  have hProjectedErrorLe :
      ‖b‖ ≤ ‖Matrix.toEuclideanLin E sTilde‖ := by
    calc
      ‖b‖ = ‖Matrix.toEuclideanLin P (Matrix.toEuclideanLin E sTilde)‖ := by
            rw [hProjectedError]
      _ ≤ ‖Matrix.toEuclideanLin E sTilde‖ := by
            simpa [P] using
              stepOrthogonalProjector_apply_le_self_local
                (s := sTilde)
                (v := Matrix.toEuclideanLin E sTilde)
                hsTilde
  have hADecomp :
      aVec = sTilde + Matrix.toEuclideanLin E sTilde := by
    rw [hErrorApply]
    abel_nf
  have hqLower :
      (15 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) ≤ q := by
    have hDotLower :
        -(1 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) ≤ dotProduct sTilde (Matrix.toEuclideanLin E sTilde) := by
      have hAbs :
          |dotProduct sTilde (Matrix.toEuclideanLin E sTilde)| ≤
            ‖sTilde‖ * ‖Matrix.toEuclideanLin E sTilde‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
          mul_comm] using
          abs_real_inner_le_norm sTilde (Matrix.toEuclideanLin E sTilde)
      have hProd :
          ‖sTilde‖ * ‖Matrix.toEuclideanLin E sTilde‖ ≤
            (1 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) := by
        calc
          ‖sTilde‖ * ‖Matrix.toEuclideanLin E sTilde‖ ≤
              ‖sTilde‖ * ((1 / 16 : ℝ) * ‖sTilde‖) := by
                exact mul_le_mul_of_nonneg_left hErrorActionLe (norm_nonneg _)
          _ = (1 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) := by
                nlinarith
      have hDotLower' :
          -(‖sTilde‖ * ‖Matrix.toEuclideanLin E sTilde‖) ≤
            dotProduct sTilde (Matrix.toEuclideanLin E sTilde) := by
        exact (abs_le.mp hAbs).1
      have hProdNeg :
          (-(1 / 16 : ℝ)) * ‖sTilde‖ ^ (2 : ℕ) ≤
            -(‖sTilde‖ * ‖Matrix.toEuclideanLin E sTilde‖) := by
        nlinarith [hProd]
      exact le_trans hProdNeg hDotLower'
    calc
      (15 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) =
          ‖sTilde‖ ^ (2 : ℕ) - (1 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) := by ring
      _ ≤ ‖sTilde‖ ^ (2 : ℕ) + dotProduct sTilde (Matrix.toEuclideanLin E sTilde) := by
            nlinarith [hDotLower]
      _ = q := by
            simp [q, hADecomp, dotProduct_add, hDotSelf]
  have hqPos : 0 < q := by
    have hLeftPos : 0 < (15 / 16 : ℝ) * ‖sTilde‖ ^ (2 : ℕ) := by
      positivity
    exact lt_of_lt_of_le hLeftPos hqLower
  have hqInvLe :
      q⁻¹ ≤ (16 / 15 : ℝ) * (‖sTilde‖ ^ (2 : ℕ))⁻¹ := by
    field_simp [hqPos.ne', hsNormSqNe] at hqLower ⊢
    nlinarith
  have hRankOne :
      frobeniusDfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤
        (1 / 15 : ℝ) * θExact ^ (2 : ℕ) * err := by
    have hbLe : ‖b‖ ≤ err * θExact * ‖sTilde‖ := by
      calc
        ‖b‖ ≤ ‖Matrix.toEuclideanLin E sTilde‖ := hProjectedErrorLe
        _ = err * θExact * ‖sTilde‖ := hErrorActionEq
    exact
      projectedRankOneCorrection_le_local
        hqPos
        hqInvLe
        hbLe
        hsNormPos
        hErrNonneg
        hThetaIcc.1
        hErrSmall
  have hNormEq :
      frobeniusDfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) =
        frobeniusDfpFrobeniusNorm (P * E * P - q⁻¹ • Matrix.vecMulVec b b) := by
    calc
      frobeniusDfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) =
          frobeniusDfpFrobeniusNorm ((1 - q⁻¹ • Matrix.vecMulVec aVec sTilde) * (E * P)) := by
              rw [hExactProjector]
      _ = frobeniusDfpFrobeniusNorm (P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde aVec)) := by
            simpa [E, aVec, q, P] using
              exactStepProjector_transposeSurface_local
                (E := E)
                (hE := hEsymm)
                sTilde
                aVec
      _ = frobeniusDfpFrobeniusNorm (P * E * P - q⁻¹ • Matrix.vecMulVec b b) := by
            rw [hOrthogonalCoreSurface]
  have hAbsorb :
      Real.sqrt (1 - θExact ^ (2 : ℕ)) + (1 / 15 : ℝ) * θExact ^ (2 : ℕ) ≤
        Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
      (sqrtOneSub_add_oneFifteenth_le_sqrtOneSubThreeEighth_local
        (t := θExact ^ (2 : ℕ))
        (by positivity)
        hThetaSqLe)
  have hSharp :
      frobeniusDfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) ≤
        Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) * err := by
    calc
      frobeniusDfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) =
          frobeniusDfpFrobeniusNorm (P * E * P - q⁻¹ • Matrix.vecMulVec b b) := hNormEq
      _ ≤ frobeniusDfpFrobeniusNorm (P * E * P) + frobeniusDfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) := by
            exact norm_sub_le _ _
      _ ≤ Real.sqrt (1 - θExact ^ (2 : ℕ)) * err +
            ((1 / 15 : ℝ) * θExact ^ (2 : ℕ) * err) := by
              gcongr
      _ = (Real.sqrt (1 - θExact ^ (2 : ℕ)) + (1 / 15 : ℝ) * θExact ^ (2 : ℕ)) * err := by
            ring
      _ ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) * err := by
            exact mul_le_mul_of_nonneg_right hAbsorb hErrNonneg
  have hBetaNonneg : 0 ≤ βk := hβk.1
  calc
    frobeniusDfpFrobeniusNorm
        (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) ≤
        Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) * err := hSharp
    _ ≤
        (Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) + (5 / 2 : ℝ) * βk) * err := by
          have hCoeff :
              Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) ≤
                Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) + (5 / 2 : ℝ) * βk :=
            le_add_of_nonneg_right (by positivity)
          exact mul_le_mul_of_nonneg_right hCoeff hErrNonneg
    _ = (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
        frobeniusDfpFrobeniusNorm E := by
          simp [θExact, err, E]

/-- Helper for Chapter05 Lemma 5.4.19: on the chosen local ball, one weighted DFP Hessian
step contracts the weighted Frobenius error up to the exact normalized secant tail once the
current weighted error is restricted by the theorem-local threshold. -/
theorem DFPFrobenius.weightedStageSigmaSurfaceBound_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ)
    (hCurrentSmall :
      frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) <
        (1 / 16 : ℝ)) :
    let Gstar : MatrixN := frobeniusDfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
    frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  set βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  rcases weightedSecantRelativeBoundOnBallLocal h A k hρ hβ hxk hxk1 with
    ⟨hRes, hβIcc⟩
  rcases weightedCurvatureDenominatorsLocal h A k hρ hβ hxk hxk1 with
    ⟨hsTilde, hCurv, _hSecantNe, hQuadraticPos⟩
  have hSymm : Btilde.IsSymm ∧ (Btilde - 1).IsSymm := by
    -- Freeze the weighted symmetry data once before moving between the weighted and Frobenius
    -- spellings.
    simpa [Gstar, S, Btilde] using weightedStageSymmetry_local h A k
  have hBtildeSymm : Btilde.IsSymm := hSymm.1
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the frozen square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hBtildePos : Btilde.PosDef := by
    -- Conjugating the positive-definite stored Hessian by the inverse square root keeps the
    -- weighted stage positive definite.
    simpa [Gstar, S, Btilde] using
      conjugatedPosDef_local hSdet hSsymm (A.matrices_posDef k)
  have hStageUpdate :
      S⁻¹ * A.B (k + 1) * S⁻¹ = bfgsHessianUpdate Btilde sTilde yTilde := by
    -- Rewrite the next stored Hessian stage in the frozen weighted BFGS coordinates once.
    simpa [Gstar, S, Btilde, sTilde, yTilde] using weightedBfgsStage_update_local h A k
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating the frozen Hessian by its inverse square root collapses to the identity.
    have hSq : S * S = Gstar := by
      simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : MatrixN) * S) * S⁻¹) := by rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            simpa using Matrix.mul_nonsing_inv_cancel_right S (1 : MatrixN) hSdet
  have hCurrentEq :
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) = frobeniusDfpFrobeniusNorm (Btilde - 1) := by
    -- The current weighted error is exactly the Frobenius norm of the frozen weighted defect.
    calc
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar)
          = frobeniusDfpFrobeniusNorm (S⁻¹ * (A.B k - Gstar) * S⁻¹) := by
              rfl
      _ = frobeniusDfpFrobeniusNorm (S⁻¹ * A.B k * S⁻¹ - 1) := by
            congr 1
            rw [show S⁻¹ * (A.B k - Gstar) * S⁻¹ =
                S⁻¹ * A.B k * S⁻¹ - S⁻¹ * Gstar * S⁻¹ by
                  simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
            rw [hConjGstar]
      _ = frobeniusDfpFrobeniusNorm (Btilde - 1) := by simp [Btilde]
  have hNextEq :
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) =
        frobeniusDfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
    -- The next weighted error is the same conjugated defect at the updated weighted stage.
    calc
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar)
          = frobeniusDfpFrobeniusNorm (S⁻¹ * (A.B (k + 1) - Gstar) * S⁻¹) := by
              rfl
      _ = frobeniusDfpFrobeniusNorm (S⁻¹ * A.B (k + 1) * S⁻¹ - 1) := by
            congr 1
            rw [show S⁻¹ * (A.B (k + 1) - Gstar) * S⁻¹ =
                S⁻¹ * A.B (k + 1) * S⁻¹ - S⁻¹ * Gstar * S⁻¹ by
                  simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
            rw [hConjGstar]
      _ = frobeniusDfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
            rw [hStageUpdate]
  let normalizedTail : MatrixN :=
    (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
      (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  let tailRemainder : MatrixN :=
    bfgsHessianUpdate Btilde sTilde yTilde - 1 - normalizedTail
  have hErrSmall : frobeniusDfpFrobeniusNorm (Btilde - 1) ≤ (1 / 16 : ℝ) := by
    -- Re-express the strict weighted-stage tube hypothesis in the frozen Frobenius coordinates.
    rw [← hCurrentEq]
    exact le_of_lt hCurrentSmall
  have hRemainder :
      frobeniusDfpFrobeniusNorm tailRemainder ≤
        (Real.sqrt
              (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
            (5 / 2 : ℝ) * βk) *
          frobeniusDfpFrobeniusNorm (Btilde - 1) := by
    -- Spend the repaired multiplicative theorem on the frozen weighted stage.
    simpa [tailRemainder] using
      (tailSubtractedExactDefectBound_local
        (βk := βk)
        (Btilde := Btilde)
        (sTilde := sTilde)
        (yTilde := yTilde)
        hβIcc
        hBtildeSymm
        hsTilde
        hCurv
        hBtildePos
        hQuadraticPos
        hErrSmall)
  have hTail :
      frobeniusDfpFrobeniusNorm normalizedTail ≤ 2 * βk := by
    -- The exact normalized secant tail is already `O(βk)` on the one-third weighted secant
    -- surface.
    have hTailBound :=
      normalizedSecantTail_le_two_beta_local
        (βk := βk)
        (sTilde := sTilde)
        (yTilde := yTilde)
        hβIcc
        hRes
        hsTilde
        hCurv
    simpa [normalizedTail] using hTailBound
  have hSplit :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        tailRemainder + normalizedTail := by
    -- Split the next weighted defect into the exact normalized tail and the tail-subtracted
    -- remainder before taking norms.
    simpa [tailRemainder, normalizedTail] using
      bfgsDefect_eq_tailSubtractedRemainder_add_normalizedSecantTail_local
        Btilde
        sTilde
        yTilde
  have hTriangle :
      frobeniusDfpFrobeniusNorm (tailRemainder + normalizedTail) ≤
        frobeniusDfpFrobeniusNorm tailRemainder + frobeniusDfpFrobeniusNorm normalizedTail := by
    exact norm_add_le _ _
  have hAngleEq :
      dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k) =
        dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
    have hConjDefect :
        ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN)) =
          Btilde - 1 := by
      calc
        ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
            = S⁻¹ * (A.B k - Gstar) * S⁻¹ := by
                simp [S]
        _ = S⁻¹ * A.B k * S⁻¹ - S⁻¹ * Gstar * S⁻¹ := by
              simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Btilde - 1 := by
              rw [hConjGstar]
    have hCurrentEqOne :
        frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) =
          frobeniusDfpFrobeniusNorm (Btilde - 1) := by
      simp [frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm]
    by_cases hden : frobeniusDfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖ = 0
    · have hZeroCases :
          frobeniusDfpFrobeniusNorm (Btilde - 1) = 0 ∨ sTilde = 0 := by
        rcases mul_eq_zero.mp hden with hNormZero | hStepNormZero
        · exact Or.inl hNormZero
        · exact Or.inr (norm_eq_zero.mp hStepNormZero)
      have hLeftZeroCase :
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) = 0 ∨
              (Matrix.toEuclideanLin (CFC.sqrt Gstar)) (A.x (k + 1)) -
                (Matrix.toEuclideanLin (CFC.sqrt Gstar)) (A.x k) =
              0 := by
        rcases hZeroCases with hNormZero | hsZero
        · exact Or.inl (by simpa [hCurrentEq] using hNormZero)
        · exact Or.inr (by simpa [S, sTilde] using hsZero)
      have hRightZeroCase :
          frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) = 0 ∨ sTilde = 0 := by
        rcases hZeroCases with hNormZero | hsZero
        · exact Or.inl (by simpa [hCurrentEqOne] using hNormZero)
        · exact Or.inr hsZero
      simp [dfpErrorAngle, hLeftZeroCase, hRightZeroCase]
    · have hLeftDenNe :
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) *
              ‖Matrix.toEuclideanLin (CFC.sqrt Gstar) (A.x (k + 1) - A.x k)‖ ≠
            0 := by
        simpa [S, sTilde, hCurrentEq] using hden
      have hRightDenNe :
          frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) *
              ‖Matrix.toEuclideanLin (CFC.sqrt (1 : MatrixN)) sTilde‖ ≠
            0 := by
        simpa [hCurrentEqOne] using hden
      have hLeftRatio :=
        dfpErrorAngle_eq_weightedRatio_of_den_ne_local
          Gstar
          (A.B k)
          (A.x (k + 1) - A.x k)
          hLeftDenNe
      have hRightRatio :=
        dfpErrorAngle_eq_weightedRatio_of_den_ne_local
          (1 : MatrixN)
          Btilde
          sTilde
          hRightDenNe
      calc
        dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k) =
            ‖Matrix.toEuclideanLin
                ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
                sTilde‖ /
              (frobeniusDfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖) := by
              simpa [S, sTilde, hCurrentEq] using hLeftRatio
        _ = ‖Matrix.toEuclideanLin (Btilde - 1) sTilde‖ /
              (frobeniusDfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖) := by
              rw [hConjDefect]
        _ = dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
              symm
              simpa [frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using hRightRatio
  calc
    frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar)
        = frobeniusDfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := hNextEq
    _ = frobeniusDfpFrobeniusNorm (tailRemainder + normalizedTail) := by rw [hSplit]
    _ ≤ frobeniusDfpFrobeniusNorm tailRemainder + frobeniusDfpFrobeniusNorm normalizedTail := hTriangle
    _ ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpFrobeniusNorm (Btilde - 1) +
        2 * βk := by
          gcongr
    _ ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpFrobeniusNorm (Btilde - 1) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          have hBetaPkg :
              βk ≤ (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) * σk ∧
                0 < ‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1 ∧
                  0 < (5 / 2 : ℝ) * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1) := by
            simpa [σk, βk] using betaBoundBySigmaMultiplier_local h A k
          have hSigmaNonneg : 0 ≤ σk := by
            dsimp [σk, frobeniusDfpSigma]
            positivity
          have hTailLe : 2 * βk ≤ (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
            nlinarith [hBetaPkg.1, hSigmaNonneg, hBetaPkg.2.1]
          linarith
    _ =
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          rw [hAngleEq, hCurrentEq]
/-
  dsimp
  set Gstar : MatrixN := frobeniusDfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  set βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  rcases weightedSecantRelativeBoundOnBallLocal h A k hρ hβ hxk hxk1 with
    ⟨_hRes, hβIcc⟩
  rcases weightedCurvatureDenominatorsLocal h A k hρ hβ hxk hxk1 with
    ⟨hsTilde, hCurv, _hSecantNe, hQuadraticPos⟩
  have hSymm : Btilde.IsSymm ∧ (Btilde - 1).IsSymm := by
    -- Freeze the weighted symmetry data once before moving between the weighted and Frobenius
    -- spellings.
    simpa [Gstar, S, Btilde] using weightedStageSymmetry_local h A k
  have hBtildeSymm : Btilde.IsSymm := hSymm.1
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the frozen square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hBtildePos : Btilde.PosDef := by
    -- Conjugating the positive-definite stored Hessian by the inverse square root keeps the
    -- weighted stage positive definite.
    simpa [Gstar, S, Btilde] using
      conjugatedPosDef_local hSdet hSsymm (A.matrices_posDef k)
  have hStageUpdate :
      S⁻¹ * A.B (k + 1) * S⁻¹ = bfgsHessianUpdate Btilde sTilde yTilde := by
    -- Rewrite the next stored Hessian stage in the frozen weighted BFGS coordinates once.
    simpa [Gstar, S, Btilde, sTilde, yTilde] using weightedBfgsStage_update_local h A k
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating the frozen Hessian by its inverse square root collapses to the identity.
    have hSq : S * S = Gstar := by
      simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : MatrixN) * S) * S⁻¹) := by rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            simpa using Matrix.mul_nonsing_inv_cancel_right S (1 : MatrixN) hSdet
  have hCurrentEq :
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) = frobeniusDfpFrobeniusNorm (Btilde - 1) := by
    -- The current weighted error is exactly the Frobenius norm of the frozen weighted defect.
    calc
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar)
          = frobeniusDfpFrobeniusNorm (S⁻¹ * (A.B k - Gstar) * S⁻¹) := by
              rfl
      _ = frobeniusDfpFrobeniusNorm (S⁻¹ * A.B k * S⁻¹ - 1) := by
            congr 1
            rw [show S⁻¹ * (A.B k - Gstar) * S⁻¹ =
                S⁻¹ * A.B k * S⁻¹ - S⁻¹ * Gstar * S⁻¹ by
                  simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
            rw [hConjGstar]
      _ = frobeniusDfpFrobeniusNorm (Btilde - 1) := by simp [Btilde]
  have hNextEq :
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) =
        frobeniusDfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
    -- The next weighted error is the same conjugated defect at the updated weighted stage.
    calc
      frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar)
          = frobeniusDfpFrobeniusNorm (S⁻¹ * (A.B (k + 1) - Gstar) * S⁻¹) := by
              rfl
      _ = frobeniusDfpFrobeniusNorm (S⁻¹ * A.B (k + 1) * S⁻¹ - 1) := by
            congr 1
            rw [show S⁻¹ * (A.B (k + 1) - Gstar) * S⁻¹ =
                S⁻¹ * A.B (k + 1) * S⁻¹ - S⁻¹ * Gstar * S⁻¹ by
                  simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]]
            rw [hConjGstar]
      _ = frobeniusDfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
            rw [hStageUpdate]
  let exactDefect : MatrixN :=
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
      ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)
  let secantTail : MatrixN :=
    (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
      (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  have hExact :
      frobeniusDfpFrobeniusNorm exactDefect ≤
        (Real.sqrt
              (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
            (5 / 2 : ℝ) * βk) *
          frobeniusDfpFrobeniusNorm (Btilde - 1) := by
    -- Spend the repaired multiplicative theorem on the frozen weighted stage.
    simpa [exactDefect, βk] using
      tailSubtractedExactDefectBound_local
        hβIcc
        hBtildeSymm
        hsTilde
        hCurv
        hBtildePos
        hQuadraticPos
        hErrSmall
  have hTail :
      frobeniusDfpFrobeniusNorm secantTail ≤
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
    -- The exact normalized secant tail is already `O(σk)` on the same local surface.
    simpa [secantTail, σk, sTilde, yTilde] using
      weightedStageNormalizedSecantTailSigmaBound_local h A k hρ hβ hxk hxk1
  have hSplit :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        exactDefect + secantTail := by
    -- Split the next weighted defect into the repaired multiplicative term plus the additive
    -- normalized secant tail.
    dsimp [exactDefect, secantTail]
    abel_nf
  have hTriangle :
      frobeniusDfpFrobeniusNorm (exactDefect + secantTail) ≤
        frobeniusDfpFrobeniusNorm exactDefect + frobeniusDfpFrobeniusNorm secantTail := by
    exact norm_add_le _ _
  have hAngleEq :
      dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k) =
        dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
    have hConjDefect :
        ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN) =
          Btilde - 1 := by
      calc
        ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)
            = S⁻¹ * (A.B k - Gstar) * S⁻¹ := by
                simp [S]
        _ = S⁻¹ * A.B k * S⁻¹ - S⁻¹ * Gstar * S⁻¹ := by
              simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = Btilde - 1 := by
              rw [hConjGstar]
    have hCurrentEqOne :
        frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) =
          frobeniusDfpFrobeniusNorm (Btilde - 1) := by
      simp [frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm]
    by_cases hden : frobeniusDfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖ = 0
    · have hZeroCases :
          frobeniusDfpFrobeniusNorm (Btilde - 1) = 0 ∨ sTilde = 0 := by
        rcases mul_eq_zero.mp hden with hNormZero | hStepNormZero
        · exact Or.inl hNormZero
        · exact Or.inr (norm_eq_zero.mp hStepNormZero)
      have hLeftZeroCase :
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) = 0 ∨
              (Matrix.toEuclideanLin (CFC.sqrt Gstar)) (A.x (k + 1)) -
                (Matrix.toEuclideanLin (CFC.sqrt Gstar)) (A.x k) =
              0 := by
        rcases hZeroCases with hNormZero | hsZero
        · exact Or.inl (by simpa [hCurrentEq] using hNormZero)
        · exact Or.inr (by simpa [S, sTilde] using hsZero)
      have hRightZeroCase :
          frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) = 0 ∨ sTilde = 0 := by
        rcases hZeroCases with hNormZero | hsZero
        · exact Or.inl (by simpa [hCurrentEqOne] using hNormZero)
        · exact Or.inr hsZero
      simp [dfpErrorAngle, hLeftZeroCase, hRightZeroCase]
    · have hLeftDenNe :
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) *
              ‖Matrix.toEuclideanLin (CFC.sqrt Gstar) (A.x (k + 1) - A.x k)‖ ≠
            0 := by
        simpa [S, sTilde, hCurrentEq] using hden
      have hRightDenNe :
          frobeniusDfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) *
              ‖Matrix.toEuclideanLin (CFC.sqrt (1 : MatrixN)) sTilde‖ ≠
            0 := by
        simpa [hCurrentEqOne] using hden
      have hLeftRatio :=
        dfpErrorAngle_eq_weightedRatio_of_den_ne_local
          Gstar
          (A.B k)
          (A.x (k + 1) - A.x k)
          hLeftDenNe
      have hRightRatio :=
        dfpErrorAngle_eq_weightedRatio_of_den_ne_local
          (1 : MatrixN)
          Btilde
          sTilde
          hRightDenNe
      calc
        dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k) =
            ‖Matrix.toEuclideanLin
                ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
                sTilde‖ /
              (frobeniusDfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖) := by
              simpa [S, sTilde, hCurrentEq] using hLeftRatio
        _ = ‖Matrix.toEuclideanLin (Btilde - 1) sTilde‖ /
              (frobeniusDfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖) := by
              rw [hConjDefect]
        _ = dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
              symm
              simpa [frobeniusDfpSqrtWeightedMatrixNorm, frobeniusDfpFrobeniusNorm] using hRightRatio
  calc
    frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar)
        = frobeniusDfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := hNextEq
    _ = frobeniusDfpFrobeniusNorm (exactDefect + secantTail) := by rw [hSplit]
    _ ≤ frobeniusDfpFrobeniusNorm exactDefect + frobeniusDfpFrobeniusNorm secantTail := hTriangle
    _ ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpFrobeniusNorm (Btilde - 1) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          gcongr
    _ =
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          rw [hAngleEq, hCurrentEq]
-/

/-- Helper for Chapter05 Lemma 5.4.19: after fixing the local ball radius and one-third
control, the theorem-local contraction owner should choose a positive current weighted-error
threshold together with positive sigma-tail coefficients before quantifying over the run and
stage. -/
theorem DFPFrobenius.weightedLocalContractionWitnesses_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    ∃ δ > 0, ∃ C2 > 0, ∃ C3 > 0, ∀ (A : DFPHessianRun D f) (k : ℕ),
      A.x k ∈ Metric.ball h.xStar ρ →
      A.x (k + 1) ∈ Metric.ball h.xStar ρ →
      frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) < δ →
        let Gstar : MatrixN := frobeniusDfpReferenceHessian h
        frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) ≤
          (Real.sqrt
                (1 - (3 / 8 : ℝ) *
                  (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
              C2 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar) *
              frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
            C3 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
  let Gstar : MatrixN := frobeniusDfpReferenceHessian h
  let S : MatrixN := CFC.sqrt Gstar
  let c : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1
  have hcPos : 0 < c := by
    -- The fixed sigma multiplier is positive because it is `1` plus a nonnegative coefficient.
    dsimp [c]
    nlinarith [h.gamma_nonneg]
  refine
    ⟨(1 / 16 : ℝ), by norm_num, (5 / 2 : ℝ) * c, mul_pos (by norm_num) hcPos,
      (5 : ℝ) * c, mul_pos (by norm_num) hcPos, ?_⟩
  intro A k hxk hxk1 hCurrentSmall
  dsimp
  set σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
  have hBetaPkg :
      βk ≤ c * σk ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
    -- Replace the exact stage coefficient `βk` by the fixed local sigma multiplier once.
    simpa [Gstar, S, c, σk, βk] using betaBoundBySigmaMultiplier_local h A k
  have hStage :=
    DFPFrobenius.weightedStageSigmaSurfaceBound_local
      h
      A
      k
      hρ
      hβ
      hxk
      hxk1
      hCurrentSmall
  have hCoeff :
      Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk ≤
        Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          ((5 / 2 : ℝ) * c) * σk := by
    -- Enlarge the exact stage coefficient by the fixed positive witness `c`.
    have hScaled : (5 / 2 : ℝ) * βk ≤ ((5 / 2 : ℝ) * c) * σk := by
      nlinarith [hBetaPkg.1]
    linarith
  have hNormNonneg :
      0 ≤ frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) := by
    -- Weighted Frobenius norms are nonnegative.
    exact norm_nonneg _
  calc
    frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          simpa [Gstar, S, σk, βk, c] using hStage
    _ ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          ((5 / 2 : ℝ) * c) * σk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * c) * σk := by
          have hScaled :
              (Real.sqrt
                    (1 - (3 / 8 : ℝ) *
                      (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
                  (5 / 2 : ℝ) * βk) *
                  frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) ≤
                (Real.sqrt
                    (1 - (3 / 8 : ℝ) *
                      (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
                  ((5 / 2 : ℝ) * c) * σk) *
                  frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) := by
            exact mul_le_mul_of_nonneg_right hCoeff hNormNonneg
          linarith
/-
  let Gstar : MatrixN := frobeniusDfpReferenceHessian h
  let S : MatrixN := CFC.sqrt Gstar
  let c : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1
  have hcPos : 0 < c := by
    -- The fixed sigma multiplier is positive because it is `1` plus a nonnegative coefficient.
    dsimp [c]
    nlinarith [h.gamma_nonneg]
  refine
    ⟨1, by norm_num, (5 / 2 : ℝ) * c, mul_pos (by norm_num) hcPos,
      (5 : ℝ) * c, mul_pos (by norm_num) hcPos, ?_⟩
  intro A k hxk hxk1 _hCurrentSmall
  dsimp
  set σk : ℝ := frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * σk
  have hBetaPkg :
      βk ≤ c * σk ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
    -- Replace the exact stage coefficient `βk` by the fixed local sigma multiplier once.
    simpa [Gstar, S, c, σk, βk] using betaBoundBySigmaMultiplier_local h A k
  have hStage :=
    DFPFrobenius.weightedStageSigmaSurfaceBound_local
      h
      A
      k
      hρ
      hβ
      hxk
      hxk1
  have hCoeff :
      Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk ≤
        Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          ((5 / 2 : ℝ) * c) * σk := by
    -- Enlarge the exact stage coefficient by the fixed positive witness `c`.
    have hScaled : (5 / 2 : ℝ) * βk ≤ ((5 / 2 : ℝ) * c) * σk := by
      nlinarith [hBetaPkg.1]
    linarith
  have hNormNonneg :
      0 ≤ frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) := by
    -- Weighted Frobenius norms are nonnegative.
    exact norm_nonneg _
  calc
    frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * (‖S⁻¹‖ ^ (2 : ℕ) * h.γ + 1)) * σk := by
          simpa [Gstar, S, σk, βk, c] using hStage
    _ ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
          ((5 / 2 : ℝ) * c) * σk) *
          frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        (5 * c) * σk := by
          have hScaled :
              (Real.sqrt
                    (1 - (3 / 8 : ℝ) *
                      (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
                  (5 / 2 : ℝ) * βk) *
                  frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) ≤
                (Real.sqrt
                    (1 - (3 / 8 : ℝ) *
                      (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
                  ((5 / 2 : ℝ) * c) * σk) *
                  frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) := by
            exact mul_le_mul_of_nonneg_right hCoeff hNormNonneg
          linarith
-/

/-- Helper for Chapter05 Lemma 5.4.19: on the chosen local ball, one weighted DFP Hessian step
contracts the weighted Frobenius error once a positive current weighted-error threshold and fixed
positive local coefficients have been chosen before the run and stage quantifiers. -/
theorem dfpWeightedErrorContractionOnBall_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρ : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (frobeniusDfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    :
    ∃ δ > 0, ∃ C2 > 0, ∃ C3 > 0, ∀ (A : DFPHessianRun D f) (k : ℕ),
      A.x k ∈ Metric.ball h.xStar ρ →
      A.x (k + 1) ∈ Metric.ball h.xStar ρ →
      frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) < δ →
        let Gstar : MatrixN := frobeniusDfpReferenceHessian h
        frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) ≤
          (Real.sqrt
                (1 - (3 / 8 : ℝ) *
                  (dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)) ^ (2 : ℕ)) +
              C2 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar) *
              frobeniusDfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
            C3 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
  -- Route correction: the repaired owner theorem already exposes sigma tails, so the exported
  -- local wrapper is now a thin adapter with no extra `βk` transport.
  simpa using
    DFPFrobenius.weightedLocalContractionWitnesses_local
      h
      hρ
      hβ

/-- Lemma 5 4 19
(`sun_yuan_merged58_sunyuanoptimizationtheorymethods_chapter05_lemma_5_4_19`,
Chapter05 Lemma 5.4.19): under the assumptions of Chapter05 Theorem 5.4.15, namely
`HasQuasiNewtonStrongLocalMinimizerAssumptions D f` together with the neighborhood one-third
condition `frobeniusDfpOneThirdConditionInNeighborhood h`, there exist `ρ > 0`, a positive current
weighted-error threshold `δ`, and positive constants `β₁`, `β₂`, and `β₃` such that every DFP
step with `A.x k, A.x (k + 1) ∈ Metric.ball h.xStar ρ` and
`frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) < δ`
satisfies the local DFP error contraction
`frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B (k + 1) - frobeniusDfpReferenceHessian h) ≤
  (Real.sqrt (1 - β₁ * dfpErrorAngle (frobeniusDfpReferenceHessian h) (A.B k) (A.x (k + 1) - A.x k)^2)
      + β₂ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar) *
    frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) +
  β₃ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar`. -/
theorem exists_local_dfp_error_contraction_constants
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : frobeniusDfpOneThirdConditionInNeighborhood h) :
    ∃ ρ > 0, ∃ δ > 0, ∃ β1 > 0, ∃ β2 > 0, ∃ β3 > 0, ∀ (A : DFPHessianRun D f) (k : ℕ),
      A.x k ∈ Metric.ball h.xStar ρ →
      A.x (k + 1) ∈ Metric.ball h.xStar ρ →
      frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) < δ →
        frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B (k + 1) - frobeniusDfpReferenceHessian h) ≤
          (Real.sqrt
              (1 -
                β1 *
                  (dfpErrorAngle (frobeniusDfpReferenceHessian h) (A.B k) (A.x (k + 1) - A.x k)) ^
                    (2 : ℕ)) +
            β2 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar) *
              frobeniusDfpSqrtWeightedMatrixNorm (frobeniusDfpReferenceHessian h) (A.B k - frobeniusDfpReferenceHessian h) +
            β3 * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
  rcases chooseLemma5419RadiusLocal h h_oneThird with ⟨ρ, hρ_pos, hρ_le_ε, hβ⟩
  rcases
      dfpWeightedErrorContractionOnBall_local
        h
        hρ_le_ε
        hβ with
    ⟨δ, hδ_pos, C2, hC2_pos, C3, hC3_pos, hLocalWitness⟩
  refine ⟨ρ, hρ_pos, δ, hδ_pos, 3 / 8, by norm_num, C2, hC2_pos, C3, hC3_pos, ?_⟩
  intro A k hxk hxk1 hCurrentSmall
  -- Reuse the sigma-surface local witness directly once the current step stays inside the
  -- chosen ball.
  simpa using hLocalWitness A k hxk hxk1 hCurrentSmall

end Chapter05Lemma5419
