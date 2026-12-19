/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Corollary_5_4_11
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_17
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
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
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20.Convergence
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20.SmallStartWitness
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_6

noncomputable section

section Chapter05Theorem5420

open Filter
open scoped MatrixOrder
open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Operator" => Point →L[ℝ] Point


namespace Chapter05Theorem5420LocalContraction

/-- Helper for Chapter05 Theorem 5.4.20: applying a nonsingular matrix after its inverse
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
          (A := M)
          (B := (1 : MatrixN))
          hMdet)
  simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
    using hmul

/-- Helper for Chapter05 Theorem 5.4.20: Euclidean matrix actions compose by matrix
multiplication. -/
theorem QuasiNewton.toEuclideanLin_mul_apply
    (A B : MatrixN)
    (z : Point) :
    Matrix.toEuclideanLin (A * B) z =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B z) := by
  -- Route correction: after removing the duplicate Frobenius owner import, prove the action
  -- composition directly at the Euclidean transport layer.
  apply WithLp.ofLp_injective
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Helper for Chapter05 Theorem 5.4.20: applying the inverse Euclidean action after a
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
            rw [QuasiNewton.toEuclideanLin_mul_apply]
    _ = s := by
          rw [Matrix.nonsing_inv_mul M hMdet]
          simp [Matrix.toEuclideanLin]

/-- Helper for Chapter05 Theorem 5.4.20: a conjugated matrix action on a weighted step collapses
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
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
      using hmul
  -- Expand the conjugated matrix action and then collapse the middle `S⁻¹ ∘ S` pair.
  calc
    Matrix.toEuclideanLin (S⁻¹ * B * S⁻¹) (Matrix.toEuclideanLin S s)
        =
      Matrix.toEuclideanLin S⁻¹
        (Matrix.toEuclideanLin B (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s))) := by
          rw [QuasiNewton.toEuclideanLin_mul_apply, QuasiNewton.toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin B s) := by
          rw [hCancel]

/-- Helper for Chapter05 Theorem 5.4.20: pairing a matrix action against a second vector moves
the matrix to the transpose side of the Euclidean dot product. -/
theorem dotProduct_toEuclideanLin_eq_transpose_local
    (A : MatrixN)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Rewrite the Euclidean pairings to the matrix `dotProduct` identity with `Aᵀ`.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
    (Matrix.dotProduct_transpose_mulVec (A := A) (x := u.ofLp) (y := v.ofLp)).symm

/-- Helper for Chapter05 Theorem 5.4.20: a symmetric invertible weight preserves the secant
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

/-- Helper for Chapter05 Theorem 5.4.20: a symmetric matrix can be moved from the left input of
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

/-- Helper for Chapter05 Theorem 5.4.20: the rank-one matrix `u vᵀ` acts on a vector `w` by the
scalar `⟪v, w⟫` times `u`. -/
theorem toEuclideanLin_vecMulVec_apply_local
    (u v w : Point) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u v) w =
      (dotProduct v w) • u := by
  apply WithLp.ofLp_injective
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct,
    mul_comm]

/-- Helper for Chapter05 Theorem 5.4.20: conjugating the self-outer-product `s sᵀ` by the fixed
symmetric weight `S` yields the weighted self-outer-product of `S s`. -/
theorem vecMulVec_weightedStep_self_conj_local
    {S : MatrixN}
    (_hSdet : IsUnit S.det)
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
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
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
            rw [← hApply, QuasiNewton.toEuclideanLin_mul_apply, QuasiNewton.toEuclideanLin_mul_apply]

/-- Helper for Chapter05 Theorem 5.4.20: one can shrink the neighborhood witness from
`dfpOneThirdConditionInNeighborhood h` to a positive radius on which the weighted secant-error
coefficient `‖S⁻¹‖² * γ * σ` already lies in `[0, 1 / 3]`. -/
theorem chooseDfpContractionRadiusLocal
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
    ∃ ρ > 0, ρ ≤ h.ε ∧
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  dsimp
  set S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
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
    have hsigma_lt : dfpSigma x xNext h.xStar < ρ := by
      have hxnorm : ‖x - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxNextNorm : ‖xNext - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxNext
      dsimp [dfpSigma]
      exact max_lt_iff.mpr ⟨hxnorm, hxNextNorm⟩
    have hρ_nonneg : 0 ≤ ρ := le_of_lt hρ_pos
    have hc0_le_c : c0 ≤ c := by
      dsimp [c]
      linarith
    have hσ_nonneg : 0 ≤ dfpSigma x xNext h.xStar := by
      dsimp [dfpSigma]
      positivity
    have hσ_le_ρ : dfpSigma x xNext h.xStar ≤ ρ := le_of_lt hsigma_lt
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
        c0 * dfpSigma x xNext h.xStar ≤ (1 / 3 : ℝ) := by
      calc
        c0 * dfpSigma x xNext h.xStar ≤ c0 * ρ := by
              exact mul_le_mul_of_nonneg_left hσ_le_ρ hc0_nonneg
        _ ≤ c * ρ := by
              exact mul_le_mul_of_nonneg_right hc0_le_c hρ_nonneg
        _ ≤ (1 / 3 : ℝ) := hupper_cut
    constructor
    · exact mul_nonneg hc0_nonneg hσ_nonneg
    · simpa [c0] using hupper
/-- Helper for Chapter05 Theorem 5.4.20: the exact Frobenius norm on `MatrixN`, used inside the
local weighted contraction layer. -/
def dfpFrobeniusNorm (M : MatrixN) : ℝ :=
  matrixFrobeniusNorm M

/-- Helper for Chapter05 Theorem 5.4.20: the square-root-weighted Frobenius defect norm
`‖A^{-1/2} E A^{-1/2}‖_F` used by the exact local contraction proofs. -/
def dfpSqrtWeightedMatrixNorm (A E : MatrixN) : ℝ :=
  dfpFrobeniusNorm ((((CFC.sqrt A)⁻¹) * E * ((CFC.sqrt A)⁻¹) : MatrixN))

/-- Helper for Chapter05 Theorem 5.4.20: the localized normalized DFP angle is the weighted
defect ratio `‖A^{-1/2} (B - A) A^{-1/2} (A^{1/2} s)‖ / (‖B - A‖_{A,1/2} ‖A^{1/2} s‖)`, with
value `0` on the guarded zero-denominator branch. -/
def dfpErrorAngle
    (A B : MatrixN) (s : Point) : ℝ :=
  let weightedStep := Matrix.toEuclideanLin (CFC.sqrt A) s
  let denom := dfpSqrtWeightedMatrixNorm A (B - A) * ‖weightedStep‖
  if denom = 0 then 0
  else
    ‖Matrix.toEuclideanLin ((((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN))
        weightedStep‖ /
      denom

/-- Helper for Chapter05 Theorem 5.4.20: away from the guarded zero denominator,
`dfpErrorAngle` is exactly the weighted normalized defect ratio used in Lemma 5.4.17. -/
theorem dfpErrorAngle_eq_weightedRatio_of_den_ne_local
    (A B : MatrixN) (s : Point)
    (hden :
      dfpSqrtWeightedMatrixNorm A (B - A) *
          ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖ ≠
        0) :
    dfpErrorAngle A B s =
      ‖Matrix.toEuclideanLin ((((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN))
          (Matrix.toEuclideanLin (CFC.sqrt A) s)‖ /
        (dfpSqrtWeightedMatrixNorm A (B - A) * ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖) := by
  -- Stay on the active branch of the guarded definition so the weighted ratio becomes explicit.
  simp [dfpErrorAngle, hden]

/-- Helper for Chapter05 Theorem 5.4.20: multiplying the weighted DFP defect norm by the
localized normalized angle recovers the transported defect ratio
`‖(B̃ - 1) s̃‖ / ‖s̃‖`. -/
theorem weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
    (G B : MatrixN) (s : Point) :
    let S : MatrixN := CFC.sqrt G
    dfpSqrtWeightedMatrixNorm G (B - G) * dfpErrorAngle G B s =
        ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
            (Matrix.toEuclideanLin S s)‖ /
        ‖Matrix.toEuclideanLin S s‖ := by
  dsimp
  by_cases hden :
      dfpSqrtWeightedMatrixNorm G (B - G) *
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ =
        0
  · -- On the guarded zero branch, either the weighted defect vanishes or the weighted step does.
    rcases mul_eq_zero.mp hden with hNorm | hStep
    · -- A zero weighted defect norm forces the transported defect matrix itself to vanish.
      have hMatrixZero :
          ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN)) = 0 := by
        -- Compare against the Frobenius norm spelling used by `dfpSqrtWeightedMatrixNorm`.
        let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
        simpa [dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm] using hNorm
      simp [dfpErrorAngle, hden, hMatrixZero]
    · -- A zero weighted step makes the transported defect ratio vanish directly.
      simp [dfpErrorAngle, hden, hStep]
  · have hAngleEq :
        dfpErrorAngle G B s =
          ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
              (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
            (dfpSqrtWeightedMatrixNorm G (B - G) *
              ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖) := by
      -- Away from the guard, the localized angle is exactly the weighted defect ratio.
      simpa using dfpErrorAngle_eq_weightedRatio_of_den_ne_local G B s hden
    have hNormNe : dfpSqrtWeightedMatrixNorm G (B - G) ≠ 0 := by
      intro hZero
      exact hden <| by simp [hZero]
    have hStepNe : ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ ≠ 0 := by
      intro hZero
      exact hden <| by simp [hZero]
    -- Cancel the weighted defect norm once so only the transported ratio survives.
    calc
      dfpSqrtWeightedMatrixNorm G (B - G) * dfpErrorAngle G B s
          =
        dfpSqrtWeightedMatrixNorm G (B - G) *
          (‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
              (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
            (dfpSqrtWeightedMatrixNorm G (B - G) *
              ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖)) := by
              rw [hAngleEq]
      _ =
        ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
            (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ := by
            field_simp [hNormNe, hStepNe, div_eq_mul_inv]

/-- Helper for Chapter05 Theorem 5.4.20: the normalized weighted-stage defect ratio is exactly
the guarded DFP angle `dfpErrorAngle`. -/
theorem stageRatio_eq_dfpErrorAngle_local
    (G B : MatrixN) (s : Point) :
    let S : MatrixN := CFC.sqrt G
    let E : MatrixN := ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
    let u : Point := Matrix.toEuclideanLin S s
    ‖Matrix.toEuclideanLin E u‖ /
        (dfpSqrtWeightedMatrixNorm G (B - G) * ‖u‖) = dfpErrorAngle G B s := by
  dsimp
  by_cases hden :
      dfpSqrtWeightedMatrixNorm G (B - G) *
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ =
        0
  · -- On the guarded zero-denominator branch, both sides reduce to `0`.
    simp [dfpErrorAngle, hden]
  · -- Away from the guarded branch, the weighted-stage ratio is definitionally the active angle.
    simpa using
      (dfpErrorAngle_eq_weightedRatio_of_den_ne_local G B s hden).symm

/-- Helper for Chapter05 Theorem 5.4.20: the localized normalized DFP angle already lies in
`[0, 1]`, so later contraction estimates can use its positivity and upper bound without reopening
the guarded denominator. -/
lemma dfpErrorAngle_mem_Icc_local
    (A B : MatrixN) (s : Point) :
    dfpErrorAngle A B s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hden :
      dfpSqrtWeightedMatrixNorm A (B - A) *
          ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖ =
        0
  · -- On the guarded zero-denominator branch, the normalized angle is definitionally `0`.
    simp [dfpErrorAngle, hden]
  · let E : MatrixN := (((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN)
    let u : Point := Matrix.toEuclideanLin (CFC.sqrt A) s
    have hden' : dfpFrobeniusNorm E * ‖u‖ ≠ 0 := by
      -- Rewrite the guarded denominator into the standard normalized-angle denominator once.
      simpa [E, u, dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm] using hden
    have hAngleIcc :
        ‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖) ∈ Set.Icc (0 : ℝ) 1 := by
      -- The active branch is exactly the Frobenius-angle ratio from Lemma 5.4.17.
      simpa [dfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc E u
    have hAngleEq :
        dfpErrorAngle A B s =
          ‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖) := by
      simpa [E, u, dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm] using
        (dfpErrorAngle_eq_weightedRatio_of_den_ne_local A B s hden)
    rw [hAngleEq]
    exact hAngleIcc

/-- Helper for Chapter05 Theorem 5.4.20: conjugating one DFP Hessian update by the fixed square
root of `dfpReferenceHessian h` gives the corresponding weighted BFGS stage. -/
theorem weightedBfgsStage_update_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let SInv : MatrixN := S⁻¹
    let Btilde : MatrixN := SInv * A.B k * SInv
    let s : Point := A.x (k + 1) - A.x k
    let y : Point := A.g (k + 1) - A.g k
    let sTilde : Point := Matrix.toEuclideanLin S s
    let yTilde : Point := Matrix.toEuclideanLin SInv y
    SInv * A.B (k + 1) * SInv = bfgsHessianUpdate Btilde sTilde yTilde := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set SInv : MatrixN := S⁻¹
  set Btilde : MatrixN := SInv * A.B k * SInv
  set s : Point := A.x (k + 1) - A.x k
  set y : Point := A.g (k + 1) - A.g k
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point := Matrix.toEuclideanLin SInv y
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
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
  rw [A.dfp_update k, jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate]
  rw [bfgsHessianUpdate_eq_explicitBase (A.B k) hBsymm s y]
  rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtildeSymm sTilde yTilde]
  rw [hWeightedDen, hWeightedQuadraticMulVec, hWeightedSecantOuter, hWeightedModelOuterMulVec]
  simpa [Btilde, SInv, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_smul, sub_eq_add_neg]

/-- Helper for Chapter05 Theorem 5.4.20: in the fixed square-root coordinates of
`dfpReferenceHessian h`, the weighted secant defect is exactly the transported frozen-Hessian
secant defect. -/
theorem sqrtWeightedSecantDiff_transport_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S (A.x (k + 1) - A.x k) =
      Matrix.toEuclideanLin S⁻¹
        ((A.g (k + 1) - A.g k) -
          Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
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
          rw [QuasiNewton.toEuclideanLin_mul_apply]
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

/-- Helper for Chapter05 Theorem 5.4.20: the realized DFP step is controlled by the local
error size `σ(xₖ, xₖ₊₁) = max {‖xₖ - x*‖, ‖xₖ₊₁ - x*‖}`. -/
theorem stepNorm_le_two_mul_sigma_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    ‖A.x (k + 1) - A.x k‖ ≤
      2 * dfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
  -- Rewrite the step through the two local errors with respect to `x*`, then bound both terms by
  -- the same `max`.
  calc
    ‖A.x (k + 1) - A.x k‖ = ‖(A.x (k + 1) - h.xStar) - (A.x k - h.xStar)‖ := by
          simp
    _ ≤ ‖A.x (k + 1) - h.xStar‖ + ‖A.x k - h.xStar‖ := norm_sub_le _ _
    _ ≤ 2 * dfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
          dsimp [dfpSigma]
          nlinarith [le_max_left ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖,
            le_max_right ‖A.x k - h.xStar‖ ‖A.x (k + 1) - h.xStar‖]

/-- Helper for Chapter05 Theorem 5.4.20: applying the inverse square-root weight to the weighted
DFP step recovers the original realized step. -/
theorem sqrtWeightedStep_recover_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)) =
      A.x (k + 1) - A.x k := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Positive definiteness of the frozen Hessian makes its square root invertible.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  -- Collapse the fixed `S⁻¹ * S` transport once and stay in the matrix-action spelling.
  calc
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k))
        = Matrix.toEuclideanLin (S⁻¹ * S) (A.x (k + 1) - A.x k) := by
            rw [QuasiNewton.toEuclideanLin_mul_apply]
    _ = A.x (k + 1) - A.x k := by
          rw [Matrix.nonsing_inv_mul S hSdet]
          simp

/-- Helper for Chapter05 Theorem 5.4.20: the original Hessian-model defect vector is exactly the
fixed square-root transport of the weighted defect vector `(B̃ₖ - 1) s̃ₖ`. -/
theorem sqrtConjugatedDefect_transport_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
    let s : Point := A.x (k + 1) - A.x k
    let sTilde : Point := Matrix.toEuclideanLin S s
    Matrix.toEuclideanLin (Btilde - 1) sTilde =
      Matrix.toEuclideanLin S⁻¹
        (Matrix.toEuclideanLin (A.B k - Gstar) s) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set s : Point := A.x (k + 1) - A.x k
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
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

/-- Helper for Chapter05 Theorem 5.4.20: if a DFP iterate lies in the distinguished ball around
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

/-- Helper for Chapter05 Theorem 5.4.20: on a smaller ball around `x*`, the secant defect against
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
        Matrix.toEuclideanLin (dfpReferenceHessian h) (A.x (k + 1) - A.x k)‖ ≤
      h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖ := by
  let sigma : ℝ := dfpSigma (A.x k) (A.x (k + 1)) h.xStar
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
    dsimp [sigma, dfpSigma]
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
        dsimp [sigma, dfpSigma]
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
        Matrix.toEuclideanLin (dfpReferenceHessian h) (A.x (k + 1) - A.x k)‖
        =
      ‖gradient f (A.x (k + 1)) - gradient f (A.x k) -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (dfpReferenceHessian h)) (A.x (k + 1) - A.x k)‖ := by
            rw [hgk1, hgk, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
            rfl
    _ ≤ h.γ * sigma * ‖A.x (k + 1) - A.x k‖ := hSecant

/-- Helper for Chapter05 Theorem 5.4.20: transporting the exact frozen-Hessian secant defect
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
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    ‖Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k) -
        Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)‖ ≤
      ‖S⁻¹‖ * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖ := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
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
    simpa [c, Matrix.toLpLin_apply] using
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
            rw [sqrtWeightedSecantDiff_transport_local (h := h) (A := A) (k := k)]
    _ ≤ ‖S⁻¹‖ *
          ‖(A.g (k + 1) - A.g k) -
              Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ :=
        hTransportNorm
    _ ≤ ‖S⁻¹‖ *
          (h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖) := by
            have hFrozen :
                ‖(A.g (k + 1) - A.g k) -
                    Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ ≤
                  h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar *
                    ‖A.x (k + 1) - A.x k‖ := by
              simpa [Gstar] using
                frozenSecantPerturbation_onBall_exact h A k hρ hxk hxk1
            have hmul :
                c *
                    ‖(A.g (k + 1) - A.g k) -
                        Matrix.toEuclideanLin Gstar (A.x (k + 1) - A.x k)‖ ≤
                  c *
                    (h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar *
                      ‖A.x (k + 1) - A.x k‖) := by
              have hSnonneg : 0 ≤ c := by
                -- The frozen inverse square-root norm is nonnegative by definition.
                dsimp [c]
                rw [← Matrix.l2_opNorm_toEuclideanCLM (S⁻¹ : MatrixN)]
                exact
                  ((Matrix.toEuclideanCLM :
                      MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
                    (S⁻¹ : MatrixN)).opNorm_nonneg
              exact mul_le_mul_of_nonneg_left hFrozen hSnonneg
            simpa [c, mul_assoc] using hmul
    _ = ‖S⁻¹‖ * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar * ‖A.x (k + 1) - A.x k‖ := by
          ring

/-- Helper for Chapter05 Theorem 5.4.20: on the chosen local ball, the weighted secant residual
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
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar
    ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ ∧ βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar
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
          ≤ ‖S⁻¹‖ * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar *
              ‖A.x (k + 1) - A.x k‖ := by
                simpa [Gstar, S, sTilde, yTilde] using hPert
      _ ≤ ‖S⁻¹‖ * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar *
            (‖S⁻¹‖ * ‖sTilde‖) := by
              have hcoef_nonneg :
                  0 ≤ ‖S⁻¹‖ * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
                have hSInvNonneg : 0 ≤ ‖(S⁻¹ : MatrixN)‖ := by
                  rw [← Matrix.l2_opNorm_toEuclideanCLM (S⁻¹ : MatrixN)]
                  simpa using (Matrix.toEuclideanCLM (S⁻¹ : MatrixN)).opNorm_nonneg
                exact mul_nonneg (mul_nonneg hSInvNonneg h.gamma_nonneg) (by
                  dsimp [dfpSigma]
                  positivity)
              exact mul_le_mul_of_nonneg_left hStepNorm hcoef_nonneg
      _ = βk * ‖sTilde‖ := by
            dsimp [βk]
            ring
  exact ⟨hMain, hBetaIcc⟩

/-- Helper for Chapter05 Theorem 5.4.20: the strict secant-curvature condition makes every DFP
step nonzero. -/
theorem step_ne_zero_local
    {D : Set Point}
    {f : Point → ℝ}
    (A : DFPHessianRun D f)
    (k : ℕ) :
    A.x (k + 1) - A.x k ≠ 0 := by
  intro hStep
  have hCurv : 0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) :=
    A.secant_curvature_pos k
  -- A zero secant would collapse the strict curvature pairing to `0`.
  simpa [hStep] using hCurv

/-- Helper for Chapter05 Theorem 5.4.20: positive definiteness of the current DFP Hessian
approximation makes the step quadratic form strictly positive. -/
theorem step_quadratic_pos_local
    {D : Set Point}
    {f : Point → ℝ}
    (A : DFPHessianRun D f)
    (k : ℕ) :
    0 <
      dotProduct
        (A.x (k + 1) - A.x k)
        (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) := by
  have hStepNeLp : (A.x (k + 1)).ofLp - (A.x k).ofLp ≠ 0 := by
    intro hStepLp
    apply step_ne_zero_local A k
    simpa using congrArg (WithLp.toLp 2) hStepLp
  -- Move the quadratic form directly to the `mulVec` surface where positive definiteness acts.
  change 0 <
    dotProduct
      ((A.x (k + 1)).ofLp - (A.x k).ofLp)
      ((A.B k).mulVec ((A.x (k + 1)).ofLp - (A.x k).ofLp))
  exact (A.matrices_posDef k).dotProduct_mulVec_pos hStepNeLp

/-- Helper for Chapter05 Theorem 5.4.20: on the chosen local ball, the weighted secant pair has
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
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
    let sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar
    sTilde ≠ 0 ∧
      0 < dotProduct sTilde yTilde ∧
      dotProduct yTilde sTilde ≠ 0 ∧
      0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  set s : Point := A.x (k + 1) - A.x k
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar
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
    simpa [s] using step_ne_zero_local A k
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
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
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
            simpa [s] using step_quadratic_pos_local A k
      _ = dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
            rw [← hWeightedQuadratic]
  exact ⟨hsTildeNe, hSecantPos, hSecantNe, hQuadraticPos⟩

/-- Helper for Chapter05 Theorem 5.4.20: subtracting the identity from the dual DFP Hessian
update can first be rewritten into the explicit residual form from the owner API. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: the BFGS defect can be rewritten as the dual DFP
defect minus the direct dual-minus-BFGS correction. -/
theorem bfgsDefectViaDfpDualCoreLocal
    (B : MatrixN) (u v : Point) :
    bfgsHessianUpdate B u v - 1 =
      (dfpDualHessianUpdate B u v - 1) -
        (dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v) := by
  -- Repackage the target as the dual defect minus the direct correction before any norm bound.
  abel_nf

/-- Helper for Chapter05 Theorem 5.4.20: after rewriting the dual DFP defect through the direct
residual form, the whole expression collapses to the canonical projector term `Qᵀ E Q` plus the
two explicit residual rank-one terms built from `v - u`. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: when the weighted defect matrix `E` is symmetric, the
transpose-side projector product is the transpose of the right-projector product. -/
theorem leftProjectedNorm_eq_rightProjectedNorm_of_symm_local
    {Q E : MatrixN}
    (hEsymm : E.IsSymm) :
    (Q.transpose * E).transpose = E * Q := by
  -- Move the transpose across the product and then use symmetry of `E`.
  simp [Matrix.transpose_mul, hEsymm.eq]

/-- Helper for Chapter05 Theorem 5.4.20: the transpose-side projected defect action is
controlled by the same right-projector Frobenius norm used in the stable mixed-rank-one bound. -/
theorem leftProjectedAction_norm_le_projectedCore_local
    {Q E : MatrixN} {u : Point}
    (hEsymm : E.IsSymm) :
    ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
      dfpFrobeniusNorm (E * Q) * ‖u‖ := by
  have hMulVec :
      ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
        dfpFrobeniusNorm (Q.transpose * E) * ‖u‖ := by
    -- First bound the transpose-side action by its own Frobenius norm.
    simpa [dfpFrobeniusNorm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, l2Norm, lpNorm] using
      (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm
        (Q.transpose * E) u.ofLp)
  have hNormEq :
      dfpFrobeniusNorm (Q.transpose * E) = dfpFrobeniusNorm (E * Q) := by
    -- Then move back to the right-projector spelling using transpose invariance.
    simpa [dfpFrobeniusNorm, Matrix.transpose_mul, hEsymm.eq] using
      (Matrix.frobenius_norm_transpose (Q.transpose * E)).symm
  calc
    ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
        dfpFrobeniusNorm (Q.transpose * E) * ‖u‖ := hMulVec
    _ = dfpFrobeniusNorm (E * Q) * ‖u‖ := by rw [hNormEq]

/-- Helper for Chapter05 Theorem 5.4.20: in the weighted coordinates used for the local DFP
step, the transported Hessian `B̃` and defect matrix `E = B̃ - 1` are both symmetric. -/
theorem weightedStageSymmetry_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
    let E : MatrixN := Btilde - 1
    Btilde.IsSymm ∧ E.IsSymm := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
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

/-- Helper for Chapter05 Theorem 5.4.20: the Hessian-side Broyden direction is exactly the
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
  change
    broydenClassHessianDirection B u v =
      (Real.sqrt q)⁻¹ • Matrix.toEuclideanLin Q.transpose δ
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

/-- Helper for Chapter05 Theorem 5.4.20: the exact dual-minus-BFGS correction is the rank-one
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
      q⁻¹ •
        Matrix.vecMulVec
          (Matrix.toEuclideanLin Q.transpose δ)
          (Matrix.toEuclideanLin Q.transpose δ) := by
  let a : Point := Matrix.toEuclideanLin B u
  let δ : Point := v - a
  let ρ : ℝ := dotProduct u v
  let q : ℝ := dotProduct u a
  let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
  change
    dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v =
      q⁻¹ •
        Matrix.vecMulVec
          (Matrix.toEuclideanLin Q.transpose δ)
          (Matrix.toEuclideanLin Q.transpose δ)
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
    dfpDualHessianUpdate B u v - bfgsHessianUpdate B u v =
        Matrix.vecMulVec
          (broydenClassHessianDirection B u v)
          (broydenClassHessianDirection B u v) := by
            -- Rewrite the dual update through the exact Broyden-direction correction and cancel
            -- the common BFGS base term.
            rw [dfpDualHessianUpdate_eq_bfgsHessianUpdate_add_hessianDirection B hB u v hρ hqMulVec]
            abel_nf
    _ = Matrix.vecMulVec (c • w) (c • w) := by
          rw [hDirection]
    _ = (c * c) • Matrix.vecMulVec w w := by
          rw [hScale]
    _ = q⁻¹ • Matrix.vecMulVec w w := by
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

/-- Helper for Chapter05 Theorem 5.4.20: once the residual coefficient `c` is at most `1 / 2`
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

-- Route correction: the compact BFGS projector-base bridge remains the first missing
-- owner-level matrix identity in this support file. The scalar residual package below is now
-- stabilized and can be reused once that bridge is supplied.

/-- Helper for Chapter05 Theorem 5.4.20: the weighted secant residual bound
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

/-- Helper for Chapter05 Theorem 5.4.20: after dividing the weighted residual estimate by the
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

/-- Helper for Chapter05 Theorem 5.4.20: the two-sided projector block `Qᵀ * E * Q` inherits the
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
    dfpFrobeniusNorm (Q.transpose * E * Q) ≤
      (Real.sqrt
          (1 - (3 / 8 : ℝ) *
            (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
        (5 / 2 : ℝ) * c) * dfpFrobeniusNorm E := by
  dsimp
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
      (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [dfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc E u
  have hThetaSqIcc :
      (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ) ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hThetaIcc with ⟨hTheta_nonneg, hTheta_le_one⟩
    constructor
    · positivity
    · nlinarith
  have hRightProjector :
      dfpFrobeniusNorm (E * Q) ≤
        (Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          c) * dfpFrobeniusNorm E := by
    -- First apply the one-sided mixed-rank-one estimate to the right projector `Q`.
    have hRightProjectorRaw :
        matrixFrobeniusNorm (E * Q) ≤
          (Real.sqrt
              (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                (‖Matrix.toEuclideanLin E u‖ / (matrixFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c) * matrixFrobeniusNorm E := by
      simpa [Q, ρ, c, dotProduct_comm, norm_sub_rev, matrixFrobeniusNorm,
        div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        frobenius_rightMul_mixedRankOne_le
          (M := (1 : MatrixN))
          hOneSymm
          hOneDet
          βk
          hβk
          u
          v
          (by simpa using hres)
          (by simpa using hu)
          E
    simpa [dfpFrobeniusNorm] using hRightProjectorRaw
  have hRightDowngraded :
      dfpFrobeniusNorm (E * Q) ≤
        (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          c) * dfpFrobeniusNorm E := by
    have hSqrtLe :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) ≤
          Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) := by
      -- Lowering the projector coefficient from `α(βk)` to the uniform `3 / 8` weakens the
      -- contraction surface but keeps the statement source-facing.
      apply Real.sqrt_le_sqrt
      nlinarith [hαIcc.1, hThetaSqIcc.1, hThetaSqIcc.2]
    have hAdd :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c ≤
          Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c := by
      linarith
    exact hRightProjector.trans <|
      mul_le_mul_of_nonneg_right hAdd (by simpa [dfpFrobeniusNorm] using norm_nonneg E)
  have hLeftNormEq :
      dfpFrobeniusNorm (Q.transpose * E) = dfpFrobeniusNorm (E * Q) := by
    -- Symmetry of `E` turns the transpose-side spelling into the same right-projector norm.
    simpa [dfpFrobeniusNorm, Matrix.transpose_mul, hEsymm.eq] using
      (Matrix.frobenius_norm_transpose (Q.transpose * E)).symm
  have hLeftProjector :
      dfpFrobeniusNorm (Q.transpose * E * Q) ≤
        (Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                  (dfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) +
          c) * dfpFrobeniusNorm (Q.transpose * E) := by
    -- Apply the same one-sided estimate once more to the already projected matrix `Qᵀ * E`.
    have hLeftProjectorRaw :
        matrixFrobeniusNorm (Q.transpose * E * Q) ≤
          (Real.sqrt
              (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                    (matrixFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) +
            c) * matrixFrobeniusNorm (Q.transpose * E) := by
      simpa [Q, ρ, c, dotProduct_comm, norm_sub_rev, Matrix.mul_assoc, matrixFrobeniusNorm,
        div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
        frobenius_rightMul_mixedRankOne_le
          (M := (1 : MatrixN))
          hOneSymm
          hOneDet
          βk
          hβk
          u
          v
          (by simpa using hres)
          (by simpa using hu)
          (Q.transpose * E)
    simpa [dfpFrobeniusNorm] using hLeftProjectorRaw
  have hProjectedThetaIcc :
      (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
          (dfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ∈ Set.Icc (0 : ℝ) 1 := by
    simpa [dfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc (Q.transpose * E) u
  have hLeftCoarse :
      dfpFrobeniusNorm (Q.transpose * E * Q) ≤
        (1 + c) * dfpFrobeniusNorm (Q.transpose * E) := by
    have hSqrtLeOne :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                  (dfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) ≤
          1 := by
      refine (Real.sqrt_le_iff).2 ?_
      constructor
      · positivity
      · nlinarith [hαIcc.1, hProjectedThetaIcc.1, hProjectedThetaIcc.2]
    have hAdd :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin (Q.transpose * E) u‖ /
                  (dfpFrobeniusNorm (Q.transpose * E) * ‖u‖)) ^ (2 : ℕ)) +
            c ≤
          1 + c := by
      linarith
    exact hLeftProjector.trans <|
      mul_le_mul_of_nonneg_right hAdd
        (by simpa [dfpFrobeniusNorm] using norm_nonneg (Q.transpose * E))
  have hThreeEighths : (3 / 8 : ℝ) ∈ Set.Icc (3 / 8 : ℝ) 1 := by
    constructor <;> norm_num
  have hAbsorb :
      (1 + c) *
          (Real.sqrt
              (1 - (3 / 8 : ℝ) *
                (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c) ≤
        Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * c := by
    -- Absorb the second projector application into the same source contraction surface.
    exact projectorScalarAbsorb_local hc_nonneg hc_half hThreeEighths hThetaSqIcc
  calc
    dfpFrobeniusNorm (Q.transpose * E * Q) ≤ (1 + c) * dfpFrobeniusNorm (Q.transpose * E) :=
      hLeftCoarse
    _ = (1 + c) * dfpFrobeniusNorm (E * Q) := by rw [hLeftNormEq]
    _ ≤ (1 + c) *
          ((Real.sqrt
              (1 - (3 / 8 : ℝ) *
                (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
            c) * dfpFrobeniusNorm E) := by
            gcongr
    _ =
        ((1 + c) *
            (Real.sqrt
                (1 - (3 / 8 : ℝ) *
                  (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
              c)) *
          dfpFrobeniusNorm E := by
            ring
    _ ≤
        (Real.sqrt
            (1 - (3 / 8 : ℝ) *
              (‖Matrix.toEuclideanLin E u‖ / (dfpFrobeniusNorm E * ‖u‖)) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * c) * dfpFrobeniusNorm E := by
            exact mul_le_mul_of_nonneg_right hAbsorb
              (by simpa [dfpFrobeniusNorm] using norm_nonneg E)

/-- Helper for Chapter05 Theorem 5.4.20: on the one-third secant range, the same normalized
residual coefficient is in fact `O(βk)`. This is the coarse scalar estimate used by the local
weighted projector bound. -/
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
    -- Divide the weighted residual estimate by the positive step norm once.
    exact (div_le_iff₀ hu_norm_pos).2 hres
  have hscale : (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (1 - βk)⁻¹ * βk := by
    -- The normalized coefficient is monotone in the residual quotient.
    gcongr
  have hmain : (1 - βk)⁻¹ * βk ≤ (3 / 2 : ℝ) * βk := by
    have hbound : βk / (1 - βk) ≤ (3 / 2 : ℝ) * βk := by
      refine (div_le_iff₀ h1mb_pos).2 ?_
      nlinarith [hβk.1, hβk.2]
    -- Rewrite the scalar quotient back to the multiplicative spelling used in this file.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound
  exact hscale.trans hmain

/-- Helper for Chapter05 Theorem 5.4.20: in the frozen weighted coordinates, the mixed-rank-one
projector piece of the next BFGS defect already satisfies the source
`sqrt(1 - (3 / 8) θ²)` contraction up to the linear residual coefficient `(3 / 2) βk`. -/
theorem weightedStageProjectorCoreBound_local
    {βk : ℝ} {Btilde : MatrixN} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0) :
    let E : MatrixN := Btilde - 1
    let Q : MatrixN := 1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde
    dfpFrobeniusNorm (E * Q) ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (3 / 2 : ℝ) * βk) * dfpFrobeniusNorm E := by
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
    -- Keep the normalized angle in its guarded form so the later square-root comparison only
    -- needs the `[0, 1]` side conditions.
    simpa using dfpErrorAngle_mem_Icc_local (1 : MatrixN) Btilde sTilde
  rcases hAngleIcc with ⟨hAngle_nonneg, hAngle_le_one⟩
  by_cases hEnorm : dfpFrobeniusNorm E = 0
  · -- If the current weighted defect vanishes, then the projector piece vanishes as well.
    have hEzero : E = 0 := by
      let _ := Matrix.frobeniusNormedAddCommGroup (m := Fin n) (n := Fin n) (α := ℝ)
      simpa [dfpFrobeniusNorm] using hEnorm
    simp [E, Q, hEzero, dfpFrobeniusNorm]
  · have hsNorm_pos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
    have hsNorm_ne : ‖sTilde‖ ≠ 0 := hsNorm_pos.ne'
    have hEnorm_ne : dfpFrobeniusNorm E ≠ 0 := hEnorm
    have hCurrentNorm :
        dfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) = dfpFrobeniusNorm E := by
      -- At the identity weight, the square-root-weighted defect norm is exactly the Frobenius
      -- norm of the current weighted defect matrix `E = B̃ - 1`.
      simpa [E, dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm]
    have hAngleMul :
      dfpFrobeniusNorm E * dfpErrorAngle (1 : MatrixN) Btilde sTilde =
        ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
      -- Specialize the weighted-angle identity at `A = 1` so the transported defect is exactly
      -- the frozen current error `E = B̃ - 1`.
      calc
        dfpFrobeniusNorm E * dfpErrorAngle (1 : MatrixN) Btilde sTilde
            = dfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) *
                dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
                  rw [hCurrentNorm]
        _ = ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
              simpa [E] using
                (weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
                  (G := (1 : MatrixN))
                  (B := Btilde)
                  (s := sTilde))
    have hAngleEq :
        ‖Matrix.toEuclideanLin E sTilde‖ / (dfpFrobeniusNorm E * ‖sTilde‖) =
          dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
      -- Divide the angle identity by the nonzero Frobenius norm once so the core bound uses the
      -- guarded source angle `dfpErrorAngle`.
      apply mul_right_cancel₀ hEnorm_ne
      calc
        (‖Matrix.toEuclideanLin E sTilde‖ / (dfpFrobeniusNorm E * ‖sTilde‖)) *
              dfpFrobeniusNorm E
            = ‖Matrix.toEuclideanLin E sTilde‖ / ‖sTilde‖ := by
                field_simp [hEnorm_ne, hsNorm_ne, mul_comm, mul_left_comm, mul_assoc]
        _ = dfpFrobeniusNorm E * dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
              rw [hAngleMul]
        _ = dfpErrorAngle (1 : MatrixN) Btilde sTilde * dfpFrobeniusNorm E := by
              ring
    have hAlpha :
        ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) ∈ Set.Icc (3 / 8 : ℝ) 1 := by
      simpa [pow_two] using residualControlAlpha_formula_mem_Icc βk hβk
    have hSqrtLe :
        Real.sqrt
            (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
              (‖Matrix.toEuclideanLin E sTilde‖ / (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) ≤
          Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) := by
      -- The coefficient from Lemma 5.4.17 is uniformly at least `3 / 8`.
      apply Real.sqrt_le_sqrt
      rw [hAngleEq]
      nlinarith [hAlpha.1, hAngle_nonneg, hAngle_le_one]
    have hMainCore :
        dfpFrobeniusNorm (E * Q) ≤
          (Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (1 - βk)⁻¹ * ‖yTilde - sTilde‖ / ‖sTilde‖) * dfpFrobeniusNorm E := by
      -- Rewrite Lemma 5.4.17 directly into the local `dfpFrobeniusNorm` spelling.
      simpa [E, Q, dfpFrobeniusNorm, norm_sub_rev, dotProduct_comm] using hCoreRaw
    have hMain :
        dfpFrobeniusNorm (E * Q) ≤
          (Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * dfpFrobeniusNorm E := by
      have hAdd :
          Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (1 - βk)⁻¹ * ‖yTilde - sTilde‖ / ‖sTilde‖ ≤
            Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk := by
        linarith
      exact hMainCore.trans <|
        mul_le_mul_of_nonneg_right hAdd (by
          simpa [dfpFrobeniusNorm] using (norm_nonneg E))
    have hLift :
        (Real.sqrt
              (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                (‖Matrix.toEuclideanLin E sTilde‖ /
                    (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
            (3 / 2 : ℝ) * βk) * dfpFrobeniusNorm E ≤
          (Real.sqrt
                (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * dfpFrobeniusNorm E := by
      have hSumLe :
          Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk ≤
            Real.sqrt
                (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk := by
        linarith
      exact mul_le_mul_of_nonneg_right hSumLe (norm_nonneg _)
    calc
      dfpFrobeniusNorm (E * Q) ≤
          (Real.sqrt
                (1 - ((1 - 2 * βk) / (1 - βk ^ (2 : ℕ))) *
                  (‖Matrix.toEuclideanLin E sTilde‖ /
                      (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * dfpFrobeniusNorm E := hMain
      _ ≤
          (Real.sqrt
                (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
              (3 / 2 : ℝ) * βk) * dfpFrobeniusNorm E := by
                exact hLift

/-- Helper for Chapter05 Theorem 5.4.20: the weighted model residual `δ = ỹ - B̃ s̃` splits
into the transported secant residual minus the current weighted defect action. -/
theorem weightedModelResidual_eq_secantResidual_sub_errorApply_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    δ = (yTilde - sTilde) - Matrix.toEuclideanLin E sTilde := by
  dsimp
  -- Rewrite `B̃ s̃` once as `(1 + E) s̃` so the secant residual and defect action separate.
  calc
    yTilde - Matrix.toEuclideanLin Btilde sTilde
        = yTilde - Matrix.toEuclideanLin ((Btilde - 1) + 1) sTilde := by simp
    _ = yTilde -
          (Matrix.toEuclideanLin (Btilde - 1) sTilde + Matrix.toEuclideanLin 1 sTilde) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec]
    _ = (yTilde - sTilde) - Matrix.toEuclideanLin (Btilde - 1) sTilde := by
          simp

/-- Helper for Chapter05 Theorem 5.4.20: applying the right projector to the weighted model
residual keeps the transported secant residual and the current weighted defect action as
separate terms. -/
theorem projectedModelResidual_through_projector_split_local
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
  -- Route correction: split the model residual before taking any rank-one norm estimate so the
  -- secant residual stays visible in the later active-stage closing step.
  rw [show yTilde - Matrix.toEuclideanLin Btilde sTilde =
      (yTilde - sTilde) - Matrix.toEuclideanLin E sTilde by
        simpa [E] using
          weightedModelResidual_eq_secantResidual_sub_errorApply_local Btilde sTilde yTilde]
  rw [LinearMap.map_sub, QuasiNewton.toEuclideanLin_mul_apply]

-- Route correction: the residual-bucket norm estimate is the remaining scalar/matrix bridge
-- needed after the curvature and coefficient adapters above. The current support frontier keeps
-- that norm calculation isolated to the main contraction theorem instead of leaving a broken
-- standalone helper here.

/-- Helper for Chapter05 Theorem 5.4.20: the rank-one matrix `u vᵀ` has operator norm at most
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
              (norm_inner_le_norm (𝕜 := ℝ) z v)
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

/-- Helper for Chapter05 Theorem 5.4.20: the additive rank-one residual bucket from the weighted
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
  -- Convert the rank-one operator norm to the scalar quotient and divide by the secant
  -- curvature only once at the end.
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

/-- Helper for Chapter05 Theorem 5.4.20: the transpose-side projector sends the weighted secant
residual `ỹ - s̃` to the exact curvature-scaled secant vector minus the original step. -/
theorem projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0) :
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) =
      ((‖sTilde‖ ^ (2 : ℕ) / ρ) • yTilde) - sTilde := by
  dsimp
  have hsSq : dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    -- Normalize the self-pairing once so the projector computation closes by scalar algebra.
    simpa [pow_two, dotProduct] using (EuclideanSpace.norm_sq_eq (x := sTilde)).symm
  -- Expand the frozen projector `Qᵀ` once and then collect the scalar secant-curvature terms.
  apply WithLp.ofLp_injective
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, hsSq]
  field_simp [hρ]
  ring

/-- Helper for Chapter05 Theorem 5.4.20: on the one-third secant range, the normalized projector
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
    have hScaled := mul_le_mul_of_nonneg_left hCurvLower (le_of_lt (inv_pos.mpr h1mb_pos))
    have hMain :
        ‖sTilde‖ ^ (2 : ℕ) ≤ (1 - βk)⁻¹ * dotProduct sTilde yTilde := by
      simpa [mul_assoc, h1mb_pos.ne', inv_mul_cancel₀] using hScaled
    exact (div_le_iff₀ hρ).2 hMain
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
          dotProduct (sTilde - yTilde) sTilde / dotProduct sTilde yTilde := by
      have hsSq :
          ‖sTilde‖ ^ (2 : ℕ) = dotProduct sTilde sTilde := by
        simpa [pow_two, dotProduct] using (EuclideanSpace.norm_sq_eq (x := sTilde))
      calc
        (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1
            = (dotProduct sTilde sTilde / dotProduct sTilde yTilde) - 1 := by
                rw [hsSq]
        _ = (dotProduct sTilde sTilde - dotProduct sTilde yTilde) / dotProduct sTilde yTilde := by
              field_simp [hρ.ne']
        _ = dotProduct (sTilde - yTilde) sTilde / dotProduct sTilde yTilde := by
              congr 1
              simp [dotProduct_sub, dotProduct_comm]
    have hDotAbs :
        |dotProduct (sTilde - yTilde) sTilde| ≤ ‖sTilde‖ * ‖yTilde - sTilde‖ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, norm_sub_rev, mul_comm,
        dotProduct_comm] using
        (abs_real_inner_le_norm (sTilde - yTilde) sTilde)
    rw [hRewrite, abs_div, abs_of_pos hρ]
    have hMain :
        |dotProduct (sTilde - yTilde) sTilde| * ‖sTilde‖ ≤
          ‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖ := by
      calc
        |dotProduct (sTilde - yTilde) sTilde| * ‖sTilde‖
            ≤ (‖sTilde‖ * ‖yTilde - sTilde‖) * ‖sTilde‖ := by
                exact mul_le_mul_of_nonneg_right hDotAbs (norm_nonneg _)
        _ = ‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖ := by
              ring
    calc
      |dotProduct (sTilde - yTilde) sTilde| / dotProduct sTilde yTilde * ‖sTilde‖
          = (|dotProduct (sTilde - yTilde) sTilde| * ‖sTilde‖) / dotProduct sTilde yTilde := by
              field_simp [hρ.ne']
      _ ≤ (‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖) / dotProduct sTilde yTilde := by
            exact div_le_div_of_nonneg_right hMain (le_of_lt hρ)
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

/-- Helper for Chapter05 Theorem 5.4.20: the explicit secant-residual cross bucket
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
            exact mul_le_mul_of_nonneg_right hCoef (by positivity)
      _ = (2 * βk) * ((1 - βk) * ‖sTilde‖ ^ (2 : ℕ)) := by ring
      _ ≤ (2 * βk) * dotProduct sTilde yTilde := by
            have hβ_nonneg : 0 ≤ 2 * βk := by nlinarith [hβk.1]
            gcongr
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

/-- Helper for Chapter05 Theorem 5.4.20: the Frobenius norm of a rank-one matrix is bounded by
the product of the two vector norms. -/
lemma vecMulVec_frobeniusNorm_le_mul_local
    (u v : Point) :
    dfpFrobeniusNorm (Matrix.vecMulVec u v) ≤ ‖u‖ * ‖v‖ := by
  exact le_of_eq <| by
    simpa [dfpFrobeniusNorm] using frobenius_norm_vecMulVec_eq u v

/-- Helper for Chapter05 Theorem 5.4.20: the explicit secant-residual cross bucket
`ρ⁻¹ (ỹ - s̃) ỹᵀ` also satisfies the same `O(βₖ)` bound in Frobenius norm. -/
theorem weightedResidualCrossBucketFrobeniusBound_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hcurv : 0 < dotProduct sTilde yTilde) :
    dfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde) ≤
      2 * βk := by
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
      dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec r yTilde) ≤ ‖((ρ⁻¹ : ℝ) • r)‖ * ‖yTilde‖ := by
    rw [hScaledRankOne]
    exact vecMulVec_frobeniusNorm_le_mul_local ((ρ⁻¹ : ℝ) • r) yTilde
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
            exact mul_le_mul_of_nonneg_right hCoef (by positivity)
      _ = (2 * βk) * ((1 - βk) * ‖sTilde‖ ^ (2 : ℕ)) := by ring
      _ ≤ (2 * βk) * dotProduct sTilde yTilde := by
            have hβk_nonneg : 0 ≤ 2 * βk := by nlinarith [hβk.1]
            gcongr
  calc
    dfpFrobeniusNorm ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde)
        = dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec r yTilde) := by
            simp [r, ρ]
    _ ≤ ‖((ρ⁻¹ : ℝ) • r)‖ * ‖yTilde‖ := hRaw
    _ = |ρ|⁻¹ * (‖r‖ * ‖yTilde‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring
    _ = (‖r‖ * ‖yTilde‖) / dotProduct sTilde yTilde := by
          rw [show ρ = dotProduct sTilde yTilde by rfl, abs_of_pos hcurv]
          field_simp [hcurv.ne']
    _ ≤ 2 * βk := by
          exact (div_le_iff₀ hcurv).2 hProdLeCurv

/-- Helper for Chapter05 Theorem 5.4.20: the symmetric Hessian-side BFGS update admits the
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
  -- Reuse the compiled projector identity from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.bfgsHessianUpdate_eq_compactProjectorBase_local")
      B hB u v hQuad)

/-- Helper for Chapter05 Theorem 5.4.20: subtracting the identity from the compact BFGS stage
exposes the current defect together with the two explicit rank-one correction terms. -/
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
  -- Reuse the compiled explicit-defect normal form from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.bfgsDefect_eq_mixedProjector_add_correctionBundle_local")
      B hB u v _hρ hq)

/-- Helper for Chapter05 Theorem 5.4.20: the transpose-side projector sends the weighted model
residual `δ = v - B u` to the exact linear combination `(q / ρ) v - a`, where `a = B u`,
`ρ = uᵀ v`, and `q = uᵀ a`. -/
theorem projectedModelResidual_eq_scaledSecant_minus_action_local
    (B : MatrixN) (u v : Point)
    (hρ : dotProduct u v ≠ 0) :
    let a : Point := Matrix.toEuclideanLin B u
    let δ : Point := v - a
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • v - a := by
  -- Reuse the compiled projector-action identity from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.projectedModelResidual_eq_scaledSecant_minus_action_local")
      B u v hρ)

/-- Helper for Chapter05 Theorem 5.4.20: after isolating the current weighted defect
`E = B̃ - 1`, the next BFGS defect splits into the stable projector core `E * Q`, the explicit
secant-residual bucket, and one mixed cross-correction term. -/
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
  -- Reuse the compiled projector-core decomposition from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.bfgsDefect_eq_projectorCore_add_crossCorrection_local")
      Btilde hBtilde sTilde yTilde hρ hq)

/-- Helper for Chapter05 Theorem 5.4.20: split the mixed cross correction before taking norms so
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
  -- Reuse the compiled cross-correction split from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local")
      Btilde sTilde yTilde)

/-- Helper for Chapter05 Theorem 5.4.20: when the weighted defect is symmetric, the transpose-side
projected action is exactly the transpose action of the stable right-projector core `E * Q`. -/
theorem projectedErrorAction_eq_rowAction_on_projectedCore_local
    {Q E : MatrixN} {s : Point}
    (hEsymm : E.IsSymm) :
    Matrix.toEuclideanLin (Q.transpose * E) s =
      Matrix.toEuclideanLin (E * Q).transpose s := by
  -- Reuse the compiled transpose-side rewrite from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.projectedErrorAction_eq_rowAction_on_projectedCore_local")
      (Q := Q) (E := E) (s := s) hEsymm)

/-- Helper for Chapter05 Theorem 5.4.20: once the transpose-side weighted defect action is
rewritten onto the stable `E * Q` spelling, the projected-error-action bucket is left
multiplication of the same core by the rank-one factor `q⁻¹ a sᵀ`. -/
theorem projectedErrorAction_eq_leftProjector_mul_projectedCore_local
    {Q E : MatrixN} {a s : Point} {q : ℝ}
    (hEsymm : E.IsSymm) :
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s) =
      (q⁻¹ • Matrix.vecMulVec a s) * (E * Q) := by
  -- Reuse the compiled left-projector rewrite from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.projectedErrorAction_eq_leftProjector_mul_projectedCore_local")
      (Q := Q) (E := E) (a := a) (s := s) (q := q) hEsymm)

/-- Helper for Chapter05 Theorem 5.4.20: after rewriting the mixed cross correction through the
projected-model residual `δ = ỹ - B̃ s̃`, the unstable part of the BFGS defect is recoupled back
to the exact `E * Q + q⁻¹ a (Qᵀ δ)ᵀ` normal form. -/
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
  -- Reuse the compiled coupled normal form from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.coupledDefect_normalForm_local")
      Btilde hBtilde sTilde yTilde)

/-- Helper for Chapter05 Theorem 5.4.20: the coupled unstable block is exactly the explicit
rank-one-difference core `E + ρ⁻¹ s̃ ỹᵀ - q⁻¹ a aᵀ`. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: the projected-error-action bucket is controlled by the
right-projector core norm once the outer-product factor and the transpose-side action are bounded
separately. -/
theorem projectedErrorAction_norm_le_scaledProjectedCore_local
    {Q E : MatrixN} {a s : Point} {q : ℝ}
    (hEsymm : E.IsSymm) :
    ‖q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s)‖ ≤
      |q|⁻¹ * ‖a‖ * dfpFrobeniusNorm (E * Q) * ‖s‖ := by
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
    _ ≤ ‖((q⁻¹ : ℝ) • a)‖ * (dfpFrobeniusNorm (E * Q) * ‖s‖) := by
          exact mul_le_mul_of_nonneg_left
            (leftProjectedAction_norm_le_projectedCore_local (Q := Q) (E := E) (u := s) hEsymm)
            (norm_nonneg _)
    _ = |q|⁻¹ * ‖a‖ * dfpFrobeniusNorm (E * Q) * ‖s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring_nf

/-- Helper for Chapter05 Theorem 5.4.20: after splitting the mixed cross correction into the
transported secant-residual bucket and the projected current-error bucket, the latter recombines
exactly with the stable right-projector core. -/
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
  -- Reuse the compiled left-projector split from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.bfgsDefect_eq_leftProjectedCore_plus_residualBundle_local")
      Btilde hBtilde sTilde yTilde hρ hq)

/-- Helper for Chapter05 Theorem 5.4.20: refining the exact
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
    rw [hADecomp]
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    ring
  have hBaseSplit :
      bfgsHessianUpdate Btilde sTilde yTilde - 1
        =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
    -- Reuse the proved exact stage splitting before renaming the projected residual.
    simpa [E, a, ρ, q, Q] using
      bfgsDefect_eq_leftProjectedCore_plus_residualBundle_local
        Btilde
        hBtilde
        sTilde
        yTilde
        hρ
        hq
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a projectedResidual) := by
            -- Rename the projected secant residual once, without changing the exact stage split.
            simpa [projectedResidual] using hBaseSplit
    _ =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (q⁻¹ • Matrix.vecMulVec sTilde projectedResidual +
            q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual)) := by
            rw [hRankOneSplit]
    _ =
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) projectedResidual) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec sTilde projectedResidual) := by
            abel_nf

/-- Helper for Chapter05 Theorem 5.4.20: subtracting the exact normalized secant tail from the
next weighted BFGS defect leaves only the projector-controlled remainder and the reciprocal-gap
bucket built from the projected secant residual. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: the next weighted defect is exactly the sum of the
tail-subtracted remainder and the exact normalized secant tail. -/
theorem bfgsDefect_eq_tailSubtractedRemainder_add_normalizedSecantTail_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let tail : MatrixN :=
      (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      (bfgsHessianUpdate Btilde sTilde yTilde - 1 - tail) + tail := by
  dsimp
  -- Repackage the full next defect into the tail-subtracted remainder plus the exact secant tail.
  abel_nf

/-- Helper for Chapter05 Theorem 5.4.20: the exact left orthogonal projector onto `s⊥` is
Frobenius-contractive on every matrix. -/
theorem stepOrthogonalProjector_mul_le_self_local
    {s : Point}
    (hs : s ≠ 0)
    (M : MatrixN) :
    dfpFrobeniusNorm
        (((1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) * M) ≤
      dfpFrobeniusNorm M := by
  let P : MatrixN := (1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
  have hDotSelf : dotProduct s s = ‖s‖ ^ (2 : ℕ) := by
    -- Normalize the self-pairing once so the projector coefficient matches the source theorem.
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq s).symm
  have hPsymm : P.transpose = P := by
    -- The orthogonal projector onto `s⊥` is symmetric, so transpose moves it to the right.
    simp [P, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec]
  have hTranspose :
      dfpFrobeniusNorm (P * M) = dfpFrobeniusNorm (M.transpose * P) := by
    -- Move the left projector to the right-projector surface by one Frobenius-transpose rewrite.
    calc
      dfpFrobeniusNorm (P * M) = dfpFrobeniusNorm ((P * M).transpose) := by
            simpa [dfpFrobeniusNorm] using (Matrix.frobenius_norm_transpose (P * M)).symm
      _ = dfpFrobeniusNorm (M.transpose * P.transpose) := by
            simp [dfpFrobeniusNorm, Matrix.transpose_mul]
      _ = dfpFrobeniusNorm (M.transpose * P) := by
            rw [hPsymm]
  have hProj :
      dfpFrobeniusNorm (M.transpose * P) ≤
        Real.sqrt
            (1 -
                (‖Matrix.toEuclideanLin M.transpose s‖ /
                    (dfpFrobeniusNorm M.transpose * ‖s‖)) ^ (2 : ℕ)) *
            dfpFrobeniusNorm M.transpose := by
    -- Apply the existing right-projector contraction theorem at the exact `β = 0` self-secant
    -- specialization, with `E = Mᵀ`.
    simpa [P, dfpFrobeniusNorm, hDotSelf] using
      (frobenius_rightMul_rankOneProjector_le
        (M := (1 : MatrixN))
        (hM := Matrix.isSymm_one)
        (hMdet := by simpa)
        (β := 0)
        (hβ := by norm_num)
        (s := s)
        (y := s)
        (hres := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply])
        (hMs := by simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hs)
        (E := M.transpose))
  have hThetaIcc :
      ‖Matrix.toEuclideanLin M.transpose s‖ /
          (dfpFrobeniusNorm M.transpose * ‖s‖) ∈ Set.Icc (0 : ℝ) 1 := by
    -- The normalized Frobenius angle stays in `[0, 1]`, so the square-root prefactor is at most
    -- `1`.
    simpa [dfpFrobeniusNorm] using normalizedFrobeniusAngle_mem_Icc M.transpose s
  let θ : ℝ :=
    ‖Matrix.toEuclideanLin M.transpose s‖ / (dfpFrobeniusNorm M.transpose * ‖s‖)
  have hSqrtLe : Real.sqrt (1 - θ ^ (2 : ℕ)) ≤ 1 := by
    have hArgNonneg : 0 ≤ 1 - θ ^ (2 : ℕ) := by
      nlinarith [hThetaIcc.1, hThetaIcc.2]
    have hArgLe : 1 - θ ^ (2 : ℕ) ≤ 1 := by
      nlinarith [sq_nonneg θ]
    have hSq : (Real.sqrt (1 - θ ^ (2 : ℕ))) ^ (2 : ℕ) = 1 - θ ^ (2 : ℕ) := by
      simpa [pow_two] using Real.sq_sqrt hArgNonneg
    nlinarith [Real.sqrt_nonneg (1 - θ ^ (2 : ℕ)), hSq, hArgLe]
  have hNormTranspose : dfpFrobeniusNorm M.transpose = dfpFrobeniusNorm M := by
    -- Frobenius norm is transpose-invariant, so the right-projector estimate returns to `M`.
    simpa [dfpFrobeniusNorm] using (Matrix.frobenius_norm_transpose M)
  have hMulLe :
      Real.sqrt (1 - θ ^ (2 : ℕ)) * dfpFrobeniusNorm M.transpose ≤
        dfpFrobeniusNorm M.transpose := by
    -- After bounding the square-root prefactor by `1`, multiply once by the nonnegative norm.
    have hScaled :
        Real.sqrt (1 - θ ^ (2 : ℕ)) * dfpFrobeniusNorm M.transpose ≤
          1 * dfpFrobeniusNorm M.transpose := by
      exact mul_le_mul_of_nonneg_right hSqrtLe (norm_nonneg (M.transpose))
    simpa using hScaled
  calc
    dfpFrobeniusNorm (P * M) = dfpFrobeniusNorm (M.transpose * P) := hTranspose
    _ ≤ Real.sqrt (1 - θ ^ (2 : ℕ)) * dfpFrobeniusNorm M.transpose := by
          simpa [θ] using hProj
    _ ≤ dfpFrobeniusNorm M.transpose := hMulLe
    _ = dfpFrobeniusNorm M := hNormTranspose

/-- Helper for Chapter05 Theorem 5.4.20: the exact step-projector remainder has the same
Frobenius norm after transposing to the right-projector surface `P * E * (1 - q⁻¹ s aᵀ)`. -/
theorem exactStepProjector_transposeSurface_local
    {E : MatrixN}
    (hE : E.IsSymm)
    (s a : Point) :
    let P : MatrixN := (1 : MatrixN) - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s
    let q : ℝ := dotProduct s a
    dfpFrobeniusNorm
        ((1 - q⁻¹ • Matrix.vecMulVec a s) * (E * P)) =
      dfpFrobeniusNorm
        (P * E * (1 - q⁻¹ • Matrix.vecMulVec s a)) := by
  dsimp
  -- Rewrite the exact step-projector product once by transpose invariance so later bounds can
  -- stay on the right-projector surface.
  calc
    dfpFrobeniusNorm
        ((1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec a s) *
          (E * (1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s)))
        =
      dfpFrobeniusNorm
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
      dfpFrobeniusNorm
        (((1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s).transpose *
            E.transpose) *
          (1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec s a)) := by
            simp [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_smul,
              Matrix.transpose_vecMulVec]
    _ =
      dfpFrobeniusNorm
        (((1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) * E) *
          (1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec s a)) := by
            simp [hE.eq]
    _ =
      dfpFrobeniusNorm
        ((1 - (‖s‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec s s) * E *
          (1 - (dotProduct s a)⁻¹ • Matrix.vecMulVec s a)) := by
            rw [Matrix.mul_assoc]

/-- Helper for Theorem 5 4 20: on the transpose-side exact projector surface, expanding the
orthogonal projector `P` once isolates the orthogonal core `P * E * P` and leaves only the
explicit projected rank-one correction `q⁻¹ • bbᵀ`. -/
theorem exactStepProjector_transposeSurface_eq_orthogonalCore_minus_rankOne_local
    (Btilde : MatrixN)
    (sTilde : Point)
    (hq : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    let P : MatrixN := 1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
    let b : Point := Matrix.toEuclideanLin P a
    P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde a) =
      P * E * P - q⁻¹ • Matrix.vecMulVec b b := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  set P : MatrixN := 1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  set b : Point := Matrix.toEuclideanLin P a
  have hq0 : q ≠ 0 := by
    simpa [q, a] using hq.ne'
  have hsNormPos : 0 < ‖sTilde‖ := by
    apply norm_pos_iff.mpr
    intro hsZero
    have : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) = 0 := by
      simp [hsZero]
    exact hq.ne' this
  have hsNormSqPos : 0 < ‖sTilde‖ ^ (2 : ℕ) := by
    positivity
  have hsNormSqNe : ‖sTilde‖ ^ (2 : ℕ) ≠ 0 := hsNormSqPos.ne'
  have hDotSelf : dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hStepProjectorZero : Matrix.toEuclideanLin P sTilde = 0 := by
    ext i
    simp [P, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hDotSelf]
    field_simp [hsNormSqNe]
    ring
  have hErrorApply : Matrix.toEuclideanLin E sTilde = a - sTilde := by
    simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  have hProjectedError : b = Matrix.toEuclideanLin P (Matrix.toEuclideanLin E sTilde) := by
    rw [hErrorApply]
    simp [b, LinearMap.map_sub, hStepProjectorZero]
  have hProjectedAction : Matrix.toEuclideanLin (P * E) sTilde = b := by
    rw [show Matrix.toEuclideanLin (P * E) sTilde =
        Matrix.toEuclideanLin P (Matrix.toEuclideanLin E sTilde) by
          simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]]
    exact hProjectedError.symm
  have hProjectorSplit :
      P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde a) =
        P * E - q⁻¹ • Matrix.vecMulVec b a := by
    calc
      P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde a)
          = P * E - q⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin (P * E) sTilde) a := by
              simp [sub_eq_add_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec,
                Matrix.mul_assoc]
      _ = P * E - q⁻¹ • Matrix.vecMulVec b a := by
            rw [hProjectedAction]
  have hOrthogonalCoreSplit :
      P * E * P = P * E - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec b sTilde := by
    calc
      P * E * P
          = P * E * (1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
              simp [P]
      _ = P * E - (‖sTilde‖ ^ (2 : ℕ))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin (P * E) sTilde) sTilde := by
              simp [sub_eq_add_neg, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_vecMulVec,
                Matrix.mul_assoc]
      _ = P * E - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec b sTilde := by
            rw [hProjectedAction]
  have hProjectedDecomposition :
      a = b + (q / (‖sTilde‖ ^ (2 : ℕ))) • sTilde := by
    ext i
    simp [b, P, q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec, hDotSelf]
    field_simp [hsNormSqNe]
    ring
  have hRankOneSplit :
      q⁻¹ • Matrix.vecMulVec b a =
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec b sTilde + q⁻¹ • Matrix.vecMulVec b b := by
    rw [hProjectedDecomposition]
    ext i j
    simp [Matrix.vecMulVec_apply]
    field_simp [hq0, hsNormSqNe]
    ring
  -- Expand the transpose-side exact projector once and rewrite the remaining cross term via `b`.
  calc
    P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde a) = P * E - q⁻¹ • Matrix.vecMulVec b a :=
      hProjectorSplit
    _ = P * E -
          ((‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec b sTilde + q⁻¹ • Matrix.vecMulVec b b) := by
            rw [hRankOneSplit]
    _ = P * E * P - q⁻¹ • Matrix.vecMulVec b b := by
          rw [hOrthogonalCoreSplit]
          abel_nf

/-- Helper for Chapter05 Theorem 5.4.20: subtracting the exact normalized secant tail rewrites the
next weighted BFGS defect to the exact self-secant slice `bfgsHessianUpdate B̃ s̃ s̃ - 1`, so the
remaining multiplicative frontier no longer depends on `ỹ`. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: the exact self-secant defect is already one left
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

/-- Helper for Chapter05 Theorem 5.4.20: subtracting the exact normalized secant tail rewrites
the next weighted BFGS defect to the exact step-projector form, so the remaining frontier is a
single multiplicative current-error estimate. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: once the exact normalized tail is removed, the remaining
matrix is the exact step-projector on the orthogonal core rather than a detached reciprocal-gap
bucket. -/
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
  -- Route correction: both surfaces are already identified with the same tail-subtracted defect,
  -- so close the bridge by pure transitivity instead of introducing a new residual normal form.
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
      (1 - (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin Btilde sTilde) sTilde) *
        ((Btilde - 1) * (1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) := by
            -- Then rewrite the same defect to the exact step-projector surface.
            simpa using
              bfgsDefect_sub_normalizedSecantTail_eq_exactStepProjector_local
                Btilde
                hBtilde
                sTilde
                yTilde
                hρ
                hq
                hsTilde

/-- Helper for Chapter05 Theorem 5.4.20: the Frobenius inner product of two rank-one matrices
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

local instance instInnerMatrixNEarly : Inner ℝ MatrixN where
  inner M N := ∑ i, ∑ j, M i j * N i j

/-- Helper for Chapter05 Theorem 5.4.20: the matrix inner product between two rank-one matrices
is the corresponding product of vector dot products. -/
lemma matrixInner_vecMulVec_vecMulVec_local
    (u v u' v' : Point) :
    inner ℝ (Matrix.vecMulVec u v) (Matrix.vecMulVec u' v') =
      dotProduct u u' * dotProduct v v' := by
  -- Rewrite the Frobenius inner product entrywise so the existing rank-one sum identity applies.
  change (∑ i, ∑ j, Matrix.vecMulVec u v i j * Matrix.vecMulVec u' v' i j) =
    dotProduct u u' * dotProduct v v'
  simpa using inner_vecMulVec_vecMulVec_local u v u' v'

/-- Helper for Chapter05 Theorem 5.4.20: use the entrywise Frobenius pairing as the exported
`Inner` structure on `MatrixN` so later helper lemmas can state orthogonality directly. -/
instance instInnerMatrixN : Inner ℝ MatrixN where
  inner M N := ∑ i, ∑ j, M i j * N i j

/-- Helper for Chapter05 Theorem 5.4.20: the Frobenius pairing on `MatrixN` is symmetric. -/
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

/-- Helper for Chapter05 Theorem 5.4.20: the Frobenius pairing is additive in the right input. -/
lemma matrixInner_add_right_local
    (M N P : MatrixN) :
    inner ℝ M (N + P) = inner ℝ M N + inner ℝ M P := by
  -- Distribute the entrywise product across the right summand.
  change (∑ i, ∑ j, M i j * (N i j + P i j)) =
    (∑ i, ∑ j, M i j * N i j) + ∑ i, ∑ j, M i j * P i j
  simp [mul_add, Finset.sum_add_distrib]

/-- Helper for Chapter05 Theorem 5.4.20: the Frobenius pairing is additive in the left input. -/
lemma matrixInner_add_left_local
    (M N P : MatrixN) :
    inner ℝ (M + N) P = inner ℝ M P + inner ℝ N P := by
  -- Reduce left additivity to the entrywise distributive law.
  change (∑ i, ∑ j, (M i j + N i j) * P i j) =
    (∑ i, ∑ j, M i j * P i j) + ∑ i, ∑ j, N i j * P i j
  simp [add_mul, Finset.sum_add_distrib]

/-- Helper for Chapter05 Theorem 5.4.20: scalar factors pull out of the Frobenius pairing on both
inputs. -/
lemma matrixInner_smul_left_right_local
    (c d : ℝ) (M N : MatrixN) :
    inner ℝ (c • M) (d • N) = (c * d) * inner ℝ M N := by
  -- Pull both scalar factors outside the entrywise sum in one step.
  change (∑ i, ∑ j, (c • M) i j * (d • N) i j) = (c * d) * ∑ i, ∑ j, M i j * N i j
  simp [mul_assoc, mul_left_comm, mul_comm, Finset.mul_sum]

/-- Helper for Chapter05 Theorem 5.4.20: the Frobenius norm square is the Frobenius pairing of a
matrix with itself. -/
lemma frobeniusNorm_sq_eq_matrixInner_self_local
    (M : MatrixN) :
    dfpFrobeniusNorm M ^ (2 : ℕ) = inner ℝ M M := by
  have hNorm :
      dfpFrobeniusNorm M = Real.sqrt (∑ i, ∑ j, |M i j| ^ (2 : ℕ)) := by
    -- Keep the proof on the explicit Frobenius spelling before squaring.
    simpa [dfpFrobeniusNorm] using (frobeniusMatrixNorm_eq M)
  have hSq :
      dfpFrobeniusNorm M ^ (2 : ℕ) = ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := by
    -- Square the normalized Frobenius formula once instead of unfolding norms repeatedly.
    calc
      dfpFrobeniusNorm M ^ (2 : ℕ) = (Real.sqrt (∑ i, ∑ j, |M i j| ^ (2 : ℕ))) ^ (2 : ℕ) := by
            rw [hNorm]
      _ = ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := by
            rw [Real.sq_sqrt]
            exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
              pow_nonneg (abs_nonneg (M i j)) 2
  calc
    dfpFrobeniusNorm M ^ (2 : ℕ) = ∑ i, ∑ j, |M i j| ^ (2 : ℕ) := hSq
    _ = ∑ i, ∑ j, M i j * M i j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro j _
          simpa [pow_two] using (sq_abs (M i j))
    _ = inner ℝ M M := by
          rfl

/-- Helper for Chapter05 Theorem 5.4.20: vanishing Frobenius pairing removes the cross term in the
Frobenius norm square of a sum. -/
lemma frobeniusNorm_sq_add_of_matrixInner_zero_local
    (M N : MatrixN)
    (hMN : inner ℝ M N = 0) :
    dfpFrobeniusNorm (M + N) ^ (2 : ℕ) = dfpFrobeniusNorm M ^ (2 : ℕ) + dfpFrobeniusNorm N ^ (2 : ℕ) := by
  have hNM : inner ℝ N M = 0 := by
    -- Symmetry of the Frobenius pairing deletes the second cross term as well.
    rw [matrixInner_symm_local]
    exact hMN
  calc
    dfpFrobeniusNorm (M + N) ^ (2 : ℕ) = inner ℝ (M + N) (M + N) := by
          exact frobeniusNorm_sq_eq_matrixInner_self_local (M + N)
    _ = inner ℝ M M + inner ℝ M N + (inner ℝ N M + inner ℝ N N) := by
          rw [matrixInner_add_left_local, matrixInner_add_right_local, matrixInner_add_right_local]
    _ = inner ℝ M M + inner ℝ N N := by
          rw [hMN, hNM]
          abel_nf
    _ = dfpFrobeniusNorm M ^ (2 : ℕ) + dfpFrobeniusNorm N ^ (2 : ℕ) := by
          rw [frobeniusNorm_sq_eq_matrixInner_self_local M,
            frobeniusNorm_sq_eq_matrixInner_self_local N]

/-- Helper for Chapter05 Theorem 5.4.20: conjugating a positive-definite stage by the invertible
square-root weight preserves positive definiteness in the local weighted coordinates. -/
theorem conjugatedPosDef_local
    {S B : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (hBpos : B.PosDef) :
    (S⁻¹ * B * S⁻¹).PosDef := by
  -- Reuse the compiled positive-definite conjugation lemma from Theorem 5.4.15.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.conjugatedPosDef_local")
      (S := S) (B := B) hSdet hSsymm hBpos)

/-- Helper for Chapter05 Theorem 5.4.20: in the orthogonal decomposition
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
    dfpFrobeniusNorm T ^ (2 : ℕ) =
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
      dfpFrobeniusNorm A ^ (2 : ℕ) = lam ^ (2 : ℕ) := by
    -- Compute the Frobenius square directly from the rank-one inner-product factorization.
    calc
      dfpFrobeniusNorm A ^ (2 : ℕ) = inner ℝ A A := by
            exact frobeniusNorm_sq_eq_matrixInner_self_local A
      _ = (lam * nrm2⁻¹) ^ (2 : ℕ) * (dotProduct sTilde sTilde) ^ (2 : ℕ) := by
            simp [A, pow_two, matrixInner_smul_left_right_local,
              matrixInner_vecMulVec_vecMulVec_local]
      _ = lam ^ (2 : ℕ) := by
            rw [hDotSelf]
            field_simp [hsNormSq_ne]
  have hB_sq :
      dfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) = 2 * (‖p‖ ^ (2 : ℕ) / nrm2) := by
    -- The two mixed rank-one pieces have equal norm and zero Frobenius pairing.
    have hB1_sq :
        dfpFrobeniusNorm B1 ^ (2 : ℕ) = ‖p‖ ^ (2 : ℕ) / nrm2 := by
      calc
        dfpFrobeniusNorm B1 ^ (2 : ℕ) = inner ℝ B1 B1 := by
              exact frobeniusNorm_sq_eq_matrixInner_self_local B1
        _ = (nrm2⁻¹) ^ (2 : ℕ) * (dotProduct sTilde sTilde * dotProduct p p) := by
              simp [B1, pow_two, matrixInner_smul_left_right_local,
                matrixInner_vecMulVec_vecMulVec_local]
        _ = ‖p‖ ^ (2 : ℕ) / nrm2 := by
              rw [hDotSelf, hpNormSq]
              field_simp [hsNormSq_ne]
    have hB2_sq :
        dfpFrobeniusNorm B2 ^ (2 : ℕ) = ‖p‖ ^ (2 : ℕ) / nrm2 := by
      calc
        dfpFrobeniusNorm B2 ^ (2 : ℕ) = inner ℝ B2 B2 := by
              exact frobeniusNorm_sq_eq_matrixInner_self_local B2
        _ = (nrm2⁻¹) ^ (2 : ℕ) * (dotProduct p p * dotProduct sTilde sTilde) := by
              simp [B2, pow_two, matrixInner_smul_left_right_local,
                matrixInner_vecMulVec_vecMulVec_local]
        _ = ‖p‖ ^ (2 : ℕ) / nrm2 := by
              rw [hDotSelf, hpNormSq]
              field_simp [hsNormSq_ne]
    have hOrth : inner ℝ B1 B2 = 0 := hB1B2
    calc
      dfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) =
          dfpFrobeniusNorm B1 ^ (2 : ℕ) + dfpFrobeniusNorm B2 ^ (2 : ℕ) := by
            simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local B1 B2 hOrth
      _ = 2 * (‖p‖ ^ (2 : ℕ) / nrm2) := by
            rw [hB1_sq, hB2_sq]
            ring
  have hC_sq :
      dfpFrobeniusNorm C ^ (2 : ℕ) =
        ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
    calc
      dfpFrobeniusNorm C ^ (2 : ℕ) = inner ℝ C C := by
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
      dfpFrobeniusNorm (A + (B1 + B2 + C)) ^ (2 : ℕ) =
        dfpFrobeniusNorm A ^ (2 : ℕ) + dfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) := by
    simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local A (B1 + B2 + C) hA_BC
  have hTailSplit :
      dfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) =
        dfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) + dfpFrobeniusNorm C ^ (2 : ℕ) := by
    simpa using frobeniusNorm_sq_add_of_matrixInner_zero_local (B1 + B2) C hBC
  have hAssoc : T = A + (B1 + B2 + C) := by
    rw [hTdecomp]
    abel_nf
  calc
    dfpFrobeniusNorm T ^ (2 : ℕ) = dfpFrobeniusNorm (A + (B1 + B2 + C)) ^ (2 : ℕ) := by
          rw [hAssoc]
    _ = dfpFrobeniusNorm A ^ (2 : ℕ) + dfpFrobeniusNorm (B1 + B2 + C) ^ (2 : ℕ) := hMainSplit
    _ =
        dfpFrobeniusNorm A ^ (2 : ℕ) +
          (dfpFrobeniusNorm (B1 + B2) ^ (2 : ℕ) + dfpFrobeniusNorm C ^ (2 : ℕ)) := by
          rw [hTailSplit]
    _ = lam ^ (2 : ℕ) + 2 * (‖p‖ ^ (2 : ℕ) / nrm2) +
          ‖p‖ ^ (4 : ℕ) / ((1 + lam) ^ (2 : ℕ) * nrm2 ^ (2 : ℕ)) := by
          rw [hA_sq, hB_sq, hC_sq]
          ring

/-- Helper for Chapter05 Theorem 5.4.20: the full next weighted BFGS defect splits exactly into
the coupled unstable block and the explicit secant-residual cross bucket. -/
theorem bfgsDefect_eq_coupledCore_plus_crossBucket_local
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
      (E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde) := by
  -- Route correction: abandon the false tail-subtracted inequality and keep only the exact
  -- coupled-core plus cross-bucket decomposition that already matches the stable API in this file.
  dsimp
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        (Btilde - 1) * (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde) +
          (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
            Matrix.vecMulVec
              (Matrix.toEuclideanLin Btilde sTilde)
              (Matrix.toEuclideanLin
                (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde).transpose
                (yTilde - Matrix.toEuclideanLin Btilde sTilde)) := by
            simpa using
              bfgsDefect_eq_projectorCore_add_crossCorrection_local
                Btilde hBtilde sTilde yTilde hρ hq
    _ =
        ((Btilde - 1) * (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde) +
            (dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹ •
              Matrix.vecMulVec
                (Matrix.toEuclideanLin Btilde sTilde)
                (Matrix.toEuclideanLin
                  (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde).transpose
                  (yTilde - Matrix.toEuclideanLin Btilde sTilde))) +
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde) := by
            abel_nf

/-- Helper for Chapter05 Theorem 5.4.20: the scalar expression from the orthogonal secant-tail
decomposition is bounded by `4 * βk^2` once `λ^2 + u ≤ βk^2` and the quartic term is absorbed
back into `u`. -/
theorem normalizedSecantTailScalarBound_local
    {βk lam u : ℝ}
    (hCombined : lam ^ (2 : ℕ) + u ≤ βk ^ (2 : ℕ))
    (hQuarticLe : u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) ≤ u) :
    lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) ≤ 4 * βk ^ (2 : ℕ) := by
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

/-- Helper for Chapter05 Theorem 5.4.20: on real Euclidean space, `dotProduct u v` is the inner
product `inner ℝ v u`. -/
lemma dotProduct_eq_inner_rev_local
    (u v : Point) :
    dotProduct u v = inner ℝ v u := by
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

/-- Helper for Chapter05 Theorem 5.4.20: on the one-third secant surface, the exact normalized
secant tail is already `O(βk)` with the sharp universal constant `2`. -/
theorem normalizedSecantTail_le_two_beta_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hCurv : 0 < dotProduct sTilde yTilde) :
    dfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      2 * βk := by
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  set lam : ℝ := dotProduct sTilde yTilde / nrm2 - 1
  set p : Point := yTilde - (1 + lam) • sTilde
  set u : ℝ := ‖p‖ ^ (2 : ℕ) / nrm2
  have hsNormSq_pos : 0 < nrm2 := by
    exact pow_pos (norm_pos_iff.mpr hsTilde) 2
  have hsNormSq_ne : nrm2 ≠ 0 := hsNormSq_pos.ne'
  have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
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
    simp [p, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hResidualDecomp : yTilde - sTilde = lam • sTilde + p := by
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
    have hDenPos : 0 < (1 + lam) ^ (2 : ℕ) := by positivity
    exact (div_le_iff₀ hDenPos).2 <| by
      calc
        u ^ (2 : ℕ) ≤ u * (1 + lam) ^ (2 : ℕ) := by
              simpa [pow_two] using mul_le_mul_of_nonneg_left hu_le_onePlusSq hu_nonneg
        _ = u * ((1 + lam) ^ (2 : ℕ)) := by ring
  have hTailSq :
      dfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ) =
        lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) := by
    have hRaw :=
      normalizedSecantTail_orthogonalSquare_local
        hsTilde
        hpOrth
        hlam_pos
    calc
      dfpFrobeniusNorm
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
      dfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ) ≤
        4 * βk ^ (2 : ℕ) := by
    calc
      dfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ^ (2 : ℕ)
          = lam ^ (2 : ℕ) + 2 * u + u ^ (2 : ℕ) / (1 + lam) ^ (2 : ℕ) := hTailSq
      _ ≤ 4 * βk ^ (2 : ℕ) :=
        normalizedSecantTailScalarBound_local hCombined hQuarticLe
  have hTailNonneg :
      0 ≤
        dfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
    exact norm_nonneg _
  nlinarith [hTailSqLe, hβk.1]

/-- Helper for Chapter05 Theorem 5.4.20: on the one-third secant surface, the exact normalized
secant tail is already `O(βk)` with the coarse universal constant `5`. -/
theorem normalizedSecantTail_le_five_beta_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hρ : 0 < dotProduct sTilde yTilde) :
    dfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      5 * βk := by
  have hTwoBeta :
      dfpFrobeniusNorm
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
        2 * βk := by
    exact normalizedSecantTail_le_two_beta_local hβk hres hsTilde hρ
  calc
    dfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) ≤
      2 * βk := hTwoBeta
    _ ≤ 5 * βk := by
          nlinarith [hβk.1]
  /-
  set r : Point := yTilde - sTilde
  set ρ : ℝ := dotProduct sTilde yTilde
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  rcases weightedSecantCurvatureBounds_local hβk hres hsTilde with
    ⟨hCurvLower, _hρne, _hyNorm⟩
  have hsNorm_pos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
  have hsNormSq_pos : 0 < nrm2 := by
    -- The squared step norm stays positive because the weighted step is nonzero.
    exact pow_pos hsNorm_pos 2
  have hsNormSq_ne : nrm2 ≠ 0 := hsNormSq_pos.ne'
  have hsSq :
      dotProduct sTilde sTilde = nrm2 := by
    -- Freeze the self-pairing once so the scalar curvature denominator uses `nrm2`.
    simpa [nrm2, dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hStepSquare :
      ‖sTilde‖ * ‖sTilde‖ = nrm2 := by
    nlinarith [hsSq]
  have hrBound : ‖r‖ ≤ βk * ‖sTilde‖ := by
    simpa [r] using hres
  have hCoeffLe :
      nrm2 / dotProduct sTilde yTilde ≤ (1 - βk)⁻¹ := by
    have h1mb_pos : 0 < 1 - βk := by
      nlinarith [hβk.2]
    have hScaled := mul_le_mul_of_nonneg_left hCurvLower (le_of_lt (inv_pos.mpr h1mb_pos))
    have hMain :
        nrm2 ≤ (1 - βk)⁻¹ * dotProduct sTilde yTilde := by
      simpa [nrm2, mul_assoc, h1mb_pos.ne', inv_mul_cancel₀, hsSq] using hScaled
    exact (div_le_iff₀ hρ).2 hMain
  have hStepResidualTerm :
      dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec sTilde r) ≤ (3 / 2 : ℝ) * βk := by
    have hScaledRankOne :
        ρ⁻¹ • Matrix.vecMulVec sTilde r = Matrix.vecMulVec ((ρ⁻¹ : ℝ) • sTilde) r := by
      ext i j
      simp [r, ρ, Matrix.vecMulVec_apply, mul_assoc]
    have hRaw :
        dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec sTilde r) ≤ ‖((ρ⁻¹ : ℝ) • sTilde)‖ * ‖r‖ := by
      rw [hScaledRankOne]
      exact vecMulVec_frobeniusNorm_le_mul_local ((ρ⁻¹ : ℝ) • sTilde) r
    have hScaled :
        |ρ|⁻¹ * (‖sTilde‖ * ‖r‖) ≤ (3 / 2 : ℝ) * βk := by
      have hProd :
          ‖sTilde‖ * ‖r‖ ≤ βk * nrm2 := by
        calc
          ‖sTilde‖ * ‖r‖ ≤ ‖sTilde‖ * (βk * ‖sTilde‖) := by
                exact mul_le_mul_of_nonneg_left hrBound (norm_nonneg _)
          _ = βk * nrm2 := by
                rw [← hStepSquare]
                ring
      have hDiv :
          (‖sTilde‖ * ‖r‖) / dotProduct sTilde yTilde ≤ βk * (1 - βk)⁻¹ := by
        calc
          (‖sTilde‖ * ‖r‖) / dotProduct sTilde yTilde
              ≤ (βk * nrm2) / dotProduct sTilde yTilde := by
                exact div_le_div_of_nonneg_right hProd (le_of_lt hρ)
          _ = βk * (nrm2 / dotProduct sTilde yTilde) := by ring
          _ ≤ βk * (1 - βk)⁻¹ := by
                exact mul_le_mul_of_nonneg_left hCoeffLe hβk.1
      have hHalf :
          βk * (1 - βk)⁻¹ ≤ (3 / 2 : ℝ) * βk := by
        nlinarith [hβk.1, hβk.2]
      rw [show |ρ| = dotProduct sTilde yTilde by rw [show ρ = dotProduct sTilde yTilde by rfl, abs_of_pos hρ]]
      rw [show |dotProduct sTilde yTilde|⁻¹ * (‖sTilde‖ * ‖r‖) =
          (‖sTilde‖ * ‖r‖) / dotProduct sTilde yTilde by
            field_simp [hρ.ne']]
      exact hDiv.trans hHalf
    calc
      dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec sTilde r) ≤ ‖((ρ⁻¹ : ℝ) • sTilde)‖ * ‖r‖ := hRaw
      _ = |ρ|⁻¹ * (‖sTilde‖ * ‖r‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv]
            ring
      _ ≤ (3 / 2 : ℝ) * βk := hScaled
  have hGapResidual :
      dfpFrobeniusNorm (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde) ≤
        (3 / 2 : ℝ) * βk := by
    have hCoeffResidual :
        |nrm2 / dotProduct sTilde yTilde - 1| ≤ (3 / 2 : ℝ) * βk := by
      have hRewrite :
          nrm2 / dotProduct sTilde yTilde - 1 =
            dotProduct (sTilde - yTilde) sTilde / dotProduct sTilde yTilde := by
        calc
          nrm2 / dotProduct sTilde yTilde - 1
              = (dotProduct sTilde sTilde / dotProduct sTilde yTilde) - 1 := by rw [hsSq]
          _ = (dotProduct sTilde sTilde - dotProduct sTilde yTilde) / dotProduct sTilde yTilde := by
                field_simp [hρ.ne']
          _ = dotProduct (sTilde - yTilde) sTilde / dotProduct sTilde yTilde := by
                congr 1
                simp [dotProduct_sub, dotProduct_comm]
      have hDotAbs :
          |dotProduct (sTilde - yTilde) sTilde| ≤ ‖sTilde - yTilde‖ * ‖sTilde‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
          mul_comm] using abs_real_inner_le_norm (sTilde - yTilde) sTilde
      have hMain :
          |dotProduct (sTilde - yTilde) sTilde| / dotProduct sTilde yTilde ≤
            βk * (1 - βk)⁻¹ := by
        calc
          |dotProduct (sTilde - yTilde) sTilde| / dotProduct sTilde yTilde
              ≤ (‖sTilde - yTilde‖ * ‖sTilde‖) / dotProduct sTilde yTilde := by
                exact div_le_div_of_nonneg_right hDotAbs (le_of_lt hρ)
          _ = (‖r‖ * ‖sTilde‖) / dotProduct sTilde yTilde := by
                simp [r, norm_sub_rev, mul_comm]
          _ ≤ βk * (1 - βk)⁻¹ := by
                have hProd :
                    ‖sTilde‖ * ‖r‖ ≤ βk * nrm2 := by
                  calc
                    ‖sTilde‖ * ‖r‖ ≤ ‖sTilde‖ * (βk * ‖sTilde‖) := by
                          exact mul_le_mul_of_nonneg_left hrBound (norm_nonneg _)
                    _ = βk * nrm2 := by
                          rw [← hStepSquare]
                          ring
                calc
                  (‖r‖ * ‖sTilde‖) / dotProduct sTilde yTilde
                      ≤ (βk * nrm2) / dotProduct sTilde yTilde := by
                          exact div_le_div_of_nonneg_right (by simpa [mul_comm] using hProd) (le_of_lt hρ)
                  _ = βk * (nrm2 / dotProduct sTilde yTilde) := by ring
                  _ ≤ βk * (1 - βk)⁻¹ := by
                        exact mul_le_mul_of_nonneg_left hCoeffLe hβk.1
      have hHalf :
          βk * (1 - βk)⁻¹ ≤ (3 / 2 : ℝ) * βk := by
        nlinarith [hβk.1, hβk.2]
      rw [hRewrite, abs_div, abs_of_pos hρ]
      exact hMain.trans hHalf
    have hVec :
        dfpFrobeniusNorm (Matrix.vecMulVec sTilde sTilde) ≤ nrm2 := by
      calc
        dfpFrobeniusNorm (Matrix.vecMulVec sTilde sTilde) ≤ ‖sTilde‖ * ‖sTilde‖ := by
              exact vecMulVec_frobeniusNorm_le_mul_local sTilde sTilde
        _ = nrm2 := hStepSquare
    have hCoeffRewrite :
        |ρ⁻¹ - nrm2⁻¹| * nrm2 = |nrm2 / dotProduct sTilde yTilde - 1| := by
      rw [show ρ = dotProduct sTilde yTilde by rfl, abs_sub_comm]
      field_simp [hsNormSq_ne, hρ.ne']
      ring_nf
    calc
      dfpFrobeniusNorm (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde)
          = |ρ⁻¹ - nrm2⁻¹| * dfpFrobeniusNorm (Matrix.vecMulVec sTilde sTilde) := by
              simpa [dfpFrobeniusNorm, Real.norm_eq_abs] using
                (norm_smul (ρ⁻¹ - nrm2⁻¹) (Matrix.vecMulVec sTilde sTilde))
      _ ≤ |ρ⁻¹ - nrm2⁻¹| * nrm2 := by
            exact mul_le_mul_of_nonneg_left hVec (abs_nonneg _)
      _ = |nrm2 / dotProduct sTilde yTilde - 1| := hCoeffRewrite
      _ ≤ (3 / 2 : ℝ) * βk := hCoeffResidual
  have hDecomp :
      ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) =
        (ρ⁻¹ • Matrix.vecMulVec r yTilde) +
          (ρ⁻¹ • Matrix.vecMulVec sTilde r) +
          (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde) := by
    -- Expand `ỹ = s̃ + r` once so the tail is split into the explicit cross terms and the
    -- scalar curvature-gap correction.
    ext i j
    simp [r, ρ, nrm2, Matrix.vecMulVec_apply, sub_eq_add_neg]
    ring
  have hCross :
      dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec r yTilde) ≤ 2 * βk := by
    -- The first cross term is the same secant-residual bucket already bounded earlier.
    simpa [r, ρ] using
      weightedResidualCrossBucketFrobeniusBound_local hβk hres hsTilde hρ
  calc
    dfpFrobeniusNorm
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)
        =
      dfpFrobeniusNorm
        ((ρ⁻¹ • Matrix.vecMulVec r yTilde) +
          (ρ⁻¹ • Matrix.vecMulVec sTilde r) +
          (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde)) := by
            rw [hDecomp]
    _ ≤
      dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec r yTilde) +
        dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec sTilde r) +
        dfpFrobeniusNorm (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde) := by
          calc
            dfpFrobeniusNorm
                ((ρ⁻¹ • Matrix.vecMulVec r yTilde) +
                  ((ρ⁻¹ • Matrix.vecMulVec sTilde r) +
                    (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde)))
                ≤
              dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec r yTilde) +
                dfpFrobeniusNorm
                  ((ρ⁻¹ • Matrix.vecMulVec sTilde r) +
                    (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde)) :=
                  norm_add_le _ _
            _ ≤
              dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec r yTilde) +
                (dfpFrobeniusNorm (ρ⁻¹ • Matrix.vecMulVec sTilde r) +
                  dfpFrobeniusNorm (((ρ⁻¹ - nrm2⁻¹) : ℝ) • Matrix.vecMulVec sTilde sTilde)) := by
                    gcongr
                    exact norm_add_le _ _
            _ = _ := by ring
    _ ≤ 2 * βk + (3 / 2 : ℝ) * βk + (3 / 2 : ℝ) * βk := by
          gcongr
    _ = 5 * βk := by
          ring
  -/

/-- Helper for Chapter05 Theorem 5.4.20: replacing the exact local coefficient
`βk = ‖S⁻¹‖² * h.γ * σk` by the fixed multiplier `c = ‖S⁻¹‖² * h.γ + 1` provides the positive
scalar package used in the tail argument. -/
theorem betaBoundBySigmaMultiplier_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
    let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
    let c : ℝ := c0 + 1
    let σk : ℝ := dfpSigma (A.x k) (A.x (k + 1)) h.xStar
    let βk : ℝ := c0 * σk
    βk ≤ c * σk ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
  dsimp
  have hc0_nonneg : 0 ≤ ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ := by
    exact mul_nonneg (by positivity) h.gamma_nonneg
  have hσ_nonneg : 0 ≤ dfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
    dsimp [dfpSigma]
    positivity
  have hc_pos : 0 <
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ + 1 := by
    linarith
  have hc0_le_c :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤
        ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ + 1 := by
    linarith
  refine ⟨?_, hc_pos, ?_⟩
  · -- The enlarged multiplier `c = c0 + 1` dominates the exact local coefficient `c0`.
    exact mul_le_mul_of_nonneg_right hc0_le_c hσ_nonneg
  · -- Positivity of `c` immediately gives the positivity of the scaled tail constant.
    have hfiveHalves : 0 < (5 / 2 : ℝ) := by norm_num
    exact mul_pos hfiveHalves hc_pos

/-- Helper for Chapter05 Theorem 5.4.20: on `0 ≤ t ≤ 1`, the relaxed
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

/-- Helper for Chapter05 Theorem 5.4.20: the exact orthogonal projector onto `s⊥` is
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

/-- Helper for Chapter05 Theorem 5.4.20: a rank-one correction built from a projected error
vector is quadratic in the current weighted defect, so the `1 / 16` tube absorbs one factor of
`err`. -/
theorem projectedRankOneCorrection_le_local
    {b s : Point} {q θ err : ℝ}
    (hqPos : 0 < q)
    (hqInvLe : q⁻¹ ≤ (16 / 15 : ℝ) * (‖s‖ ^ (2 : ℕ))⁻¹)
    (hbLe : ‖b‖ ≤ err * θ * ‖s‖)
    (hsPos : 0 < ‖s‖)
    (hErrNonneg : 0 ≤ err)
    (hθNonneg : 0 ≤ θ)
    (hErrSmall : err ≤ (1 / 16 : ℝ)) :
    dfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤ (1 / 15 : ℝ) * θ ^ (2 : ℕ) * err := by
  have hRaw :
      dfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤ q⁻¹ * (‖b‖ * ‖b‖) := by
    have hScaled :
        q⁻¹ • Matrix.vecMulVec b b = Matrix.vecMulVec ((q⁻¹ : ℝ) • b) b := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_assoc]
    calc
      dfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b)
          = dfpFrobeniusNorm (Matrix.vecMulVec ((q⁻¹ : ℝ) • b) b) := by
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
    dfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤ q⁻¹ * (‖b‖ * ‖b‖) := hRaw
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

/-- Helper for Chapter05 Theorem 5.4.20: after removing the exact normalized secant tail, the
remaining weighted BFGS defect is controlled by the orthogonal projector core and one quadratic
rank-one correction. -/
theorem tailSubtractedExactDefectBound_local
    {βk : ℝ} {Btilde : MatrixN} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hBtilde : Btilde.IsSymm)
    (hsTilde : sTilde ≠ 0)
    (hρ : 0 < dotProduct sTilde yTilde)
    (hBtildePos : Btilde.PosDef)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hErrSmall : dfpFrobeniusNorm (Btilde - 1) ≤ (1 / 16 : ℝ)) :
    let E : MatrixN := Btilde - 1
    dfpFrobeniusNorm
        (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) ≤
      (Real.sqrt (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) * dfpFrobeniusNorm E := by
  -- Route correction: rewrite the exact step-projector surface to `P * E * P - q⁻¹ bbᵀ`, then
  -- bound the orthogonal core and the explicit rank-one correction separately.
  dsimp
  set E : MatrixN := Btilde - 1
  set aVec : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde aVec
  set P : MatrixN := 1 - (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  set b : Point := Matrix.toEuclideanLin P aVec
  set θExact : ℝ := dfpErrorAngle (1 : MatrixN) Btilde sTilde
  set err : ℝ := dfpFrobeniusNorm (Btilde - 1)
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
    simpa [θExact, err, E, dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm] using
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
          hQuadraticPos
  have hRightProjector :
      dfpFrobeniusNorm (E * P) ≤
        Real.sqrt (1 - θExact ^ (2 : ℕ)) * err := by
    have hRaw :
        dfpFrobeniusNorm (E * P) ≤
          Real.sqrt
              (1 -
                (‖Matrix.toEuclideanLin E sTilde‖ /
                    (dfpFrobeniusNorm E * ‖sTilde‖)) ^ (2 : ℕ)) *
            dfpFrobeniusNorm E := by
      simpa [P, dfpFrobeniusNorm, hDotSelf] using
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
        ‖Matrix.toEuclideanLin E sTilde‖ / (dfpFrobeniusNorm E * ‖sTilde‖) = θExact := by
      simpa [θExact, err, E, dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm] using
        stageRatio_eq_dfpErrorAngle_local (1 : MatrixN) Btilde sTilde
    simpa [err, hRatioEq] using hRaw
  have hOrthogonalCore :
      dfpFrobeniusNorm (P * E * P) ≤
        Real.sqrt (1 - θExact ^ (2 : ℕ)) * err := by
    calc
      dfpFrobeniusNorm (P * E * P) = dfpFrobeniusNorm (P * (E * P)) := by
            rw [Matrix.mul_assoc]
      _ ≤ dfpFrobeniusNorm (E * P) := by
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
      dfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) ≤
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
      dfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) =
        dfpFrobeniusNorm (P * E * P - q⁻¹ • Matrix.vecMulVec b b) := by
    calc
      dfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) =
          dfpFrobeniusNorm ((1 - q⁻¹ • Matrix.vecMulVec aVec sTilde) * (E * P)) := by
              rw [hExactProjector]
      _ = dfpFrobeniusNorm (P * E * (1 - q⁻¹ • Matrix.vecMulVec sTilde aVec)) := by
            simpa [E, aVec, q, P] using
              exactStepProjector_transposeSurface_local
                (E := E)
                (hE := hEsymm)
                sTilde
                aVec
      _ = dfpFrobeniusNorm (P * E * P - q⁻¹ • Matrix.vecMulVec b b) := by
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
      dfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) ≤
        Real.sqrt (1 - (3 / 8 : ℝ) * θExact ^ (2 : ℕ)) * err := by
    calc
      dfpFrobeniusNorm
          (bfgsHessianUpdate Btilde sTilde yTilde - 1 -
            ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
              (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)) =
          dfpFrobeniusNorm (P * E * P - q⁻¹ • Matrix.vecMulVec b b) := hNormEq
      _ ≤ dfpFrobeniusNorm (P * E * P) + dfpFrobeniusNorm (q⁻¹ • Matrix.vecMulVec b b) := by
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
    dfpFrobeniusNorm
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
        dfpFrobeniusNorm E := by
          simp [θExact, err, E]

/-- Helper for Chapter05 Theorem 5.4.20: conjugating a positive-definite reference Hessian by the
inverse of its symmetric square root gives the identity matrix. -/
theorem conjugatedReferenceHessian_eq_one_local
    {Gstar : MatrixN}
    (hGstarPos : Gstar.PosDef) :
    ((CFC.sqrt Gstar)⁻¹) * Gstar * ((CFC.sqrt Gstar)⁻¹) = (1 : MatrixN) := by
  have hSunit : IsUnit (CFC.sqrt Gstar) := by
    simpa using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit (CFC.sqrt Gstar).det := (Matrix.isUnit_iff_isUnit_det _).mp hSunit
  have hSq : CFC.sqrt Gstar * CFC.sqrt Gstar = Gstar := by
    simpa [pow_two] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  calc
    ((CFC.sqrt Gstar)⁻¹) * Gstar * ((CFC.sqrt Gstar)⁻¹) =
        ((CFC.sqrt Gstar)⁻¹) * (CFC.sqrt Gstar * CFC.sqrt Gstar) * ((CFC.sqrt Gstar)⁻¹) := by
          rw [hSq]
    _ = ((((CFC.sqrt Gstar)⁻¹) * CFC.sqrt Gstar) * CFC.sqrt Gstar) * ((CFC.sqrt Gstar)⁻¹) := by
          simp [Matrix.mul_assoc]
    _ = (((1 : MatrixN) * CFC.sqrt Gstar) * ((CFC.sqrt Gstar)⁻¹)) := by
          rw [Matrix.nonsing_inv_mul (CFC.sqrt Gstar) hSdet]
    _ = CFC.sqrt Gstar * ((CFC.sqrt Gstar)⁻¹) := by simp
    _ = 1 := by
          simpa using
            Matrix.mul_nonsing_inv_cancel_right (CFC.sqrt Gstar) (1 : MatrixN) hSdet

/-- Helper for Chapter05 Theorem 5.4.20: the weighted Frobenius defect at the current DFP stage is
the Frobenius norm of the conjugated defect matrix. -/
theorem currentWeightedError_eq_conjugatedDefect_local
    {Gstar B : MatrixN}
    (hConjGstar :
      ((CFC.sqrt Gstar)⁻¹) * Gstar * ((CFC.sqrt Gstar)⁻¹) = (1 : MatrixN)) :
    dfpSqrtWeightedMatrixNorm Gstar (B - Gstar) =
      dfpFrobeniusNorm ((((CFC.sqrt Gstar)⁻¹) * B * ((CFC.sqrt Gstar)⁻¹) : MatrixN) - 1) := by
  calc
    dfpSqrtWeightedMatrixNorm Gstar (B - Gstar) =
        dfpFrobeniusNorm (((CFC.sqrt Gstar)⁻¹) * (B - Gstar) * ((CFC.sqrt Gstar)⁻¹)) := by
          rfl
    _ = dfpFrobeniusNorm
          ((((CFC.sqrt Gstar)⁻¹) * B * ((CFC.sqrt Gstar)⁻¹) : MatrixN) -
            ((CFC.sqrt Gstar)⁻¹) * Gstar * ((CFC.sqrt Gstar)⁻¹)) := by
          congr 1
          simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = dfpFrobeniusNorm ((((CFC.sqrt Gstar)⁻¹) * B * ((CFC.sqrt Gstar)⁻¹) : MatrixN) - 1) := by
          rw [hConjGstar]

/-- Helper for Chapter05 Theorem 5.4.20: the weighted Frobenius defect at the next DFP stage is
the Frobenius norm of the conjugated BFGS update defect. -/
theorem nextWeightedError_eq_updatedConjugatedDefect_local
    {Gstar Bnext Btilde : MatrixN} {sTilde yTilde : Point}
    (hStageUpdate :
      ((CFC.sqrt Gstar)⁻¹) * Bnext * ((CFC.sqrt Gstar)⁻¹) =
        bfgsHessianUpdate Btilde sTilde yTilde)
    (hConjGstar :
      ((CFC.sqrt Gstar)⁻¹) * Gstar * ((CFC.sqrt Gstar)⁻¹) = (1 : MatrixN)) :
    dfpSqrtWeightedMatrixNorm Gstar (Bnext - Gstar) =
      dfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
  calc
    dfpSqrtWeightedMatrixNorm Gstar (Bnext - Gstar) =
        dfpFrobeniusNorm (((CFC.sqrt Gstar)⁻¹) * (Bnext - Gstar) * ((CFC.sqrt Gstar)⁻¹)) := by
          rfl
    _ = dfpFrobeniusNorm
          ((((CFC.sqrt Gstar)⁻¹) * Bnext * ((CFC.sqrt Gstar)⁻¹) : MatrixN) -
            ((CFC.sqrt Gstar)⁻¹) * Gstar * ((CFC.sqrt Gstar)⁻¹)) := by
          congr 1
          simp [sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = dfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
          rw [hStageUpdate, hConjGstar]

/-- Helper for Chapter05 Theorem 5.4.20: the localized weighted angle equals the corresponding
angle of the conjugated defect at the identity reference matrix. -/
theorem weightedErrorAngle_eq_identityAngle_local
    {Gstar B Btilde : MatrixN} {s sTilde : Point}
    (hCurrentEq :
      dfpSqrtWeightedMatrixNorm Gstar (B - Gstar) = dfpFrobeniusNorm (Btilde - 1))
    (hConjDefect :
      ((((CFC.sqrt Gstar)⁻¹) * (B - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN)) = Btilde - 1)
    (hsTilde : Matrix.toEuclideanLin (CFC.sqrt Gstar) s = sTilde) :
    dfpErrorAngle Gstar B s = dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
  have hCurrentEqOne :
      dfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) =
        dfpFrobeniusNorm (Btilde - 1) := by
    simp [dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm]
  by_cases hden : dfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖ = 0
  · have hZeroCases :
        dfpFrobeniusNorm (Btilde - 1) = 0 ∨ sTilde = 0 := by
      rcases mul_eq_zero.mp hden with hNormZero | hStepNormZero
      · exact Or.inl hNormZero
      · exact Or.inr (norm_eq_zero.mp hStepNormZero)
    have hLeftZeroCase :
        dfpSqrtWeightedMatrixNorm Gstar (B - Gstar) = 0 ∨
          Matrix.toEuclideanLin (CFC.sqrt Gstar) s = 0 := by
      rcases hZeroCases with hNormZero | hsZero
      · exact Or.inl (by simpa [hCurrentEq] using hNormZero)
      · exact Or.inr (by simpa [hsTilde] using hsZero)
    have hRightZeroCase :
        dfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) = 0 ∨ sTilde = 0 := by
      rcases hZeroCases with hNormZero | hsZero
      · exact Or.inl (by simpa [hCurrentEqOne] using hNormZero)
      · exact Or.inr hsZero
    simp [dfpErrorAngle, hLeftZeroCase, hRightZeroCase]
  · have hLeftDenNe :
        dfpSqrtWeightedMatrixNorm Gstar (B - Gstar) *
            ‖Matrix.toEuclideanLin (CFC.sqrt Gstar) s‖ ≠
          0 := by
      simpa [hsTilde, hCurrentEq] using hden
    have hRightDenNe :
        dfpSqrtWeightedMatrixNorm (1 : MatrixN) (Btilde - 1) *
            ‖Matrix.toEuclideanLin (CFC.sqrt (1 : MatrixN)) sTilde‖ ≠
          0 := by
      simpa [hCurrentEqOne] using hden
    have hLeftRatio :=
      dfpErrorAngle_eq_weightedRatio_of_den_ne_local
        Gstar
        B
        s
        hLeftDenNe
    have hRightRatio :=
      dfpErrorAngle_eq_weightedRatio_of_den_ne_local
        (1 : MatrixN)
        Btilde
        sTilde
        hRightDenNe
    calc
      dfpErrorAngle Gstar B s =
          ‖Matrix.toEuclideanLin
              ((((CFC.sqrt Gstar)⁻¹) * (B - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
              sTilde‖ /
            (dfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖) := by
              simpa [hsTilde, hCurrentEq] using hLeftRatio
      _ = ‖Matrix.toEuclideanLin (Btilde - 1) sTilde‖ /
            (dfpFrobeniusNorm (Btilde - 1) * ‖sTilde‖) := by
              rw [hConjDefect]
      _ = dfpErrorAngle (1 : MatrixN) Btilde sTilde := by
            symm
            simpa [dfpSqrtWeightedMatrixNorm, dfpFrobeniusNorm] using hRightRatio

/-- Helper for Chapter05 Theorem 5.4.20: on the chosen local ball, one weighted DFP Hessian
step contracts the weighted Frobenius error up to the repaired local additive tail `2 * βk`. -/
theorem dfpWeightedErrorContractionOnBall_local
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
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hxk : A.x k ∈ Metric.ball h.xStar ρ)
    (hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ)
    {deltaTube : ℝ}
    (hdeltaTube : deltaTube ≤ (1 / 16 : ℝ))
    (hSmallTube :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (A.B k - dfpReferenceHessian h) ≤
        deltaTube) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar
    let θk : ℝ :=
      let weightedStep := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
      let denom := dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) * ‖weightedStep‖
      if denom = 0 then 0
      else
        ‖Matrix.toEuclideanLin ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
            weightedStep‖ / denom
  dfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) ≤
      (Real.sqrt (1 - (3 / 8 : ℝ) * θk ^ (2 : ℕ)) + (5 / 2 : ℝ) * βk) *
          dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        2 * βk := by
  -- Route correction: freeze the weighted coordinates once, split the next defect into the exact
  -- projector part plus the normalized secant tail, and transport the coefficient back to `θk`.
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma (A.x k) (A.x (k + 1)) h.xStar
  set θk : ℝ :=
    let weightedStep := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
    let denom := dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) * ‖weightedStep‖
    if denom = 0 then 0
    else
      ‖Matrix.toEuclideanLin
          ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
          weightedStep‖ / denom
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  set sTilde : Point := Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  rcases weightedSecantRelativeBoundOnBallLocal h A k hρ hβ hxk hxk1 with
    ⟨hRes, hβIcc⟩
  rcases weightedCurvatureDenominatorsLocal h A k hρ hβ hxk hxk1 with
    ⟨hsTilde, hCurv, _hSecantNe, hQuadraticPos⟩
  have hSymm : Btilde.IsSymm ∧ (Btilde - 1).IsSymm := by
    -- Freeze the weighted symmetry data once before moving between weighted and Frobenius spellings.
    simpa [Gstar, S, Btilde] using weightedStageSymmetry_local h A k
  have hBtildeSymm : Btilde.IsSymm := hSymm.1
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite by the standing local assumptions.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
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
    -- Conjugating the stored Hessian by the inverse square root keeps it positive definite.
    simpa [Gstar, S, Btilde] using
      conjugatedPosDef_local hSdet hSsymm (A.matrices_posDef k)
  have hStageUpdate :
      S⁻¹ * A.B (k + 1) * S⁻¹ = bfgsHessianUpdate Btilde sTilde yTilde := by
    -- Rewrite the next stored Hessian stage in frozen weighted coordinates once.
    simpa [Gstar, S, Btilde, sTilde, yTilde] using weightedBfgsStage_update_local h A k
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating the frozen Hessian by its inverse square root collapses to the identity.
    simpa [Gstar, S] using conjugatedReferenceHessian_eq_one_local (Gstar := Gstar) hGstarPos
  have hCurrentEq :
      dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) = dfpFrobeniusNorm (Btilde - 1) := by
    -- The current weighted error is exactly the Frobenius norm of the frozen weighted defect.
    simpa [Gstar, S, Btilde] using
      currentWeightedError_eq_conjugatedDefect_local
        (Gstar := Gstar)
        (B := A.B k)
        (by simpa [Gstar, S] using hConjGstar)
  have hNextEq :
      dfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar) =
        dfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := by
    -- The next weighted error is the same conjugated defect at the updated weighted stage.
    simpa [Gstar, S] using
      nextWeightedError_eq_updatedConjugatedDefect_local
        (Gstar := Gstar)
        (Bnext := A.B (k + 1))
        (Btilde := Btilde)
        (sTilde := sTilde)
        (yTilde := yTilde)
        (by simpa [Gstar, S] using hStageUpdate)
        (by simpa [Gstar, S] using hConjGstar)
  let normalizedTail : MatrixN :=
    (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
      (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  let tailRemainder : MatrixN :=
    bfgsHessianUpdate Btilde sTilde yTilde - 1 - normalizedTail
  have hTail :
      dfpFrobeniusNorm normalizedTail ≤ 2 * βk := by
    -- The exact normalized secant tail is already `O(βk)` on the one-third weighted secant
    -- surface once the orthogonal decomposition is used instead of the coarse triangle split.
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
  have hErrSmall : dfpFrobeniusNorm (Btilde - 1) ≤ (1 / 16 : ℝ) := by
    rw [← hCurrentEq]
    exact le_trans hSmallTube hdeltaTube
  have hRemainder :
      dfpFrobeniusNorm tailRemainder ≤
        (Real.sqrt
              (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
            (5 / 2 : ℝ) * βk) *
          dfpFrobeniusNorm (Btilde - 1) := by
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
  have hSplit :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        tailRemainder + normalizedTail := by
    -- Route correction: split the full next defect into the exact normalized tail and the
    -- tail-subtracted remainder before taking norms.
    simpa [tailRemainder, normalizedTail] using
      bfgsDefect_eq_tailSubtractedRemainder_add_normalizedSecantTail_local
        Btilde
        sTilde
        yTilde
  have hTriangle :
      dfpFrobeniusNorm (tailRemainder + normalizedTail) ≤
        dfpFrobeniusNorm tailRemainder + dfpFrobeniusNorm normalizedTail := by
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
    exact
      weightedErrorAngle_eq_identityAngle_local
        (Gstar := Gstar)
        (B := A.B k)
        (Btilde := Btilde)
        (s := A.x (k + 1) - A.x k)
        (sTilde := sTilde)
        hCurrentEq
        hConjDefect
        (by simpa [Gstar, S, sTilde])
  have hThetaEq :
      θk = dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k) := by
    -- The displayed coefficient `θk` is definitionally the guarded local angle.
    simp [θk, Gstar, S, dfpErrorAngle]
  calc
    dfpSqrtWeightedMatrixNorm Gstar (A.B (k + 1) - Gstar)
        = dfpFrobeniusNorm (bfgsHessianUpdate Btilde sTilde yTilde - 1) := hNextEq
    _ = dfpFrobeniusNorm (tailRemainder + normalizedTail) := by rw [hSplit]
    _ ≤ dfpFrobeniusNorm tailRemainder + dfpFrobeniusNorm normalizedTail := hTriangle
    _ ≤
      (Real.sqrt
            (1 - (3 / 8 : ℝ) * (dfpErrorAngle (1 : MatrixN) Btilde sTilde) ^ (2 : ℕ)) +
          (5 / 2 : ℝ) * βk) *
          dfpFrobeniusNorm (Btilde - 1) +
        2 * βk := by
          gcongr
    _ =
      (Real.sqrt (1 - (3 / 8 : ℝ) * θk ^ (2 : ℕ)) + (5 / 2 : ℝ) * βk) *
          dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) +
        2 * βk := by
          rw [hThetaEq, hAngleEq, hCurrentEq]

/-- Helper for Chapter05 Theorem 5.4.20: once the localized weighted error satisfies the tail
recurrence driven by a summable control sequence `sigma`, the weighted error is eventually
uniformly bounded. -/
theorem weightedErrorEventuallyBounded_of_sigmaRecurrence_local
    {a sigma : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hSigmaNonneg : ∀ k : ℕ, 0 ≤ sigma k)
    (hCpos : 0 < c)
    (hRecTail :
      ∀ n : ℕ, a (n + N + 1) ≤
        (1 + ((5 / 2 : ℝ) * c) * sigma (n + N)) * a (n + N) + (2 * c) * sigma (n + N))
    (hSigmaSum : Summable sigma) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, N ≤ k → a k ≤ M := by
  let aTail : ℕ → ℝ := fun n ↦ a (n + N)
  let sigmaTail : ℕ → ℝ := fun n ↦ sigma (n + N)
  have hRecTail' :
      ∀ n : ℕ, aTail (n + 1) ≤
        (1 + ((5 / 2 : ℝ) * c) * sigmaTail n) * aTail n + (2 * c) * sigmaTail n := by
    intro n
    simpa [aTail, sigmaTail, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hRecTail n
  have hSigmaTailSum : Summable sigmaTail := by
    simpa [sigmaTail] using (summable_nat_add_iff N).2 hSigmaSum
  have hUTailSum :
      Summable (fun n ↦ ((5 / 2 : ℝ) * c) * sigmaTail n) := by
    simpa [sigmaTail, mul_assoc, mul_left_comm, mul_comm] using
      hSigmaTailSum.mul_left ((5 / 2 : ℝ) * c)
  have hVTailSum :
      Summable (fun n ↦ (2 * c) * sigmaTail n) := by
    simpa [sigmaTail, mul_assoc, mul_left_comm, mul_comm] using
      hSigmaTailSum.mul_left (2 * c)
  rcases
      Chapter05Theorem5420Convergence.dfpWeightedErrorBounded_ofSigmaRecurrence
        (a := aTail)
        (u := fun n ↦ ((5 / 2 : ℝ) * c) * sigmaTail n)
        (v := fun n ↦ (2 * c) * sigmaTail n)
        (ha_nonneg := by
          intro n
          exact ha_nonneg (n + N))
        (hu_nonneg := by
          intro n
          exact mul_nonneg (by positivity) (hSigmaNonneg (n + N)))
        (hv_nonneg := by
          intro n
          exact mul_nonneg (by positivity) (hSigmaNonneg (n + N)))
        hRecTail'
        hUTailSum
        hVTailSum with
    ⟨M, hM⟩
  have hM_nonneg : 0 ≤ M := by
    have hTail0 : aTail 0 ≤ M := hM 0
    have hA0_nonneg : 0 ≤ aTail 0 := by
      simpa [aTail] using ha_nonneg N
    linarith
  refine ⟨M, hM_nonneg, ?_⟩
  intro k hk
  have hk' : (k - N) + N = k := Nat.sub_add_cancel hk
  simpa [aTail, hk'] using hM (k - N)

/-- Helper for Chapter05 Theorem 5.4.20: once the weighted defect ratio is written as
`a k * theta k`, a tail bound on `a k` turns its square into a scaled `delta k` bound. -/
lemma ratioSq_le_scaledDelta_of_bound_local
    {a theta ratio delta : ℕ → ℝ} {Mtail : ℝ} {k : ℕ}
    (hRatioEq : ∀ j : ℕ, ratio j = a j * theta j)
    (hDeltaDef : ∀ j : ℕ, delta j = (3 / 16 : ℝ) * a j * theta j ^ (2 : ℕ))
    (ha_nonneg : ∀ j : ℕ, 0 ≤ a j)
    (hA_le : a k ≤ Mtail) :
    ratio k ^ (2 : ℕ) ≤ ((16 / 3 : ℝ) * Mtail) * delta k := by
  -- Rewrite the ratio into the product surface where the tail bound applies directly.
  rw [hRatioEq k]
  have hThetaSqNonneg : 0 ≤ theta k ^ (2 : ℕ) := by
    positivity
  have hAA_le : a k * a k ≤ Mtail * a k := by
    exact mul_le_mul_of_nonneg_right hA_le (ha_nonneg k)
  have hScaled :
      a k * a k * theta k ^ (2 : ℕ) ≤ (Mtail * a k) * theta k ^ (2 : ℕ) := by
    exact mul_le_mul_of_nonneg_right hAA_le hThetaSqNonneg
  calc
    (a k * theta k) ^ (2 : ℕ) = a k * a k * theta k ^ (2 : ℕ) := by
      ring
    _ ≤ (Mtail * a k) * theta k ^ (2 : ℕ) := hScaled
    _ = ((16 / 3 : ℝ) * Mtail) * delta k := by
      rw [hDeltaDef k]
      ring

/-- Helper for Chapter05 Theorem 5.4.20: on a tail where the localized weighted contraction
holds and `beta k` is controlled by `c * sigma k`, the bad term is dominated by a summable
scalar majorant. -/
lemma badTerm_le_major_of_tail_bound_local
    {a sigma beta theta delta bad : ℕ → ℝ} {c Mtail : ℝ} {k : ℕ}
    (hThetaIcc : theta k ∈ Set.Icc (0 : ℝ) 1)
    (hASqNonneg : 0 ≤ a k)
    (hSigmaNonneg : 0 ≤ sigma k)
    (hA_le : a k ≤ Mtail)
    (hBetaNonneg : 0 ≤ beta k)
    (hBetaLe : beta k ≤ c * sigma k)
    (hLocal :
      a (k + 1) ≤
        (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
          2 * beta k)
    (hDeltaDef : delta k = (3 / 16 : ℝ) * a k * theta k ^ (2 : ℕ))
    (hBadDef : bad k = delta k - (a k - a (k + 1))) :
    bad k ≤ (((5 / 2 : ℝ) * Mtail + 2) * c) * sigma k := by
  have hThetaSqLe : theta k ^ (2 : ℕ) ≤ 1 := by
    nlinarith [hThetaIcc.1, hThetaIcc.2]
  have hsqrt_linear :
      Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) ≤
        1 - (3 / 16 : ℝ) * theta k ^ (2 : ℕ) := by
    have ht0 : 0 ≤ (3 / 8 : ℝ) * theta k ^ (2 : ℕ) := by
      positivity
    have ht1 : (3 / 8 : ℝ) * theta k ^ (2 : ℕ) ≤ 1 := by
      nlinarith
    -- Linearize the square root once so the decrement can telescope.
    convert Chapter05Theorem5420Convergence.sqrtOneSub_le_oneSubHalf ht0 ht1 using 1 <;> ring
  have hDeltaLe :
      delta k ≤ (5 / 2 : ℝ) * beta k * a k + 2 * beta k + (a k - a (k + 1)) := by
    have hRearranged :
        a (k + 1) ≤
          (1 - (3 / 16 : ℝ) * theta k ^ (2 : ℕ) + (5 / 2 : ℝ) * beta k) * a k +
            2 * beta k := by
      calc
        a (k + 1) ≤
            (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
              2 * beta k := hLocal
        _ ≤
            (1 - (3 / 16 : ℝ) * theta k ^ (2 : ℕ) + (5 / 2 : ℝ) * beta k) * a k +
              2 * beta k := by
              refine add_le_add ?_ le_rfl
              exact mul_le_mul_of_nonneg_right (by nlinarith [hsqrt_linear]) hASqNonneg
    rw [hDeltaDef]
    nlinarith [hRearranged, hASqNonneg]
  have hBadLe : bad k ≤ (5 / 2 : ℝ) * beta k * a k + 2 * beta k := by
    -- Repackage the delta estimate into the bad-term surface used by the telescoping lemma.
    rw [hBadDef]
    nlinarith [hDeltaLe]
  have hFirst :
      (5 / 2 : ℝ) * beta k * a k ≤ (5 / 2 : ℝ) * (c * sigma k) * Mtail := by
    calc
      (5 / 2 : ℝ) * beta k * a k ≤ (5 / 2 : ℝ) * beta k * Mtail := by
            exact mul_le_mul_of_nonneg_left hA_le (mul_nonneg (by positivity) hBetaNonneg)
      _ ≤ (5 / 2 : ℝ) * (c * sigma k) * Mtail := by
            have hCoeffNonneg : 0 ≤ (5 / 2 : ℝ) * Mtail := by
              nlinarith
            have hScaledBeta :
                ((5 / 2 : ℝ) * Mtail) * beta k ≤ ((5 / 2 : ℝ) * Mtail) * (c * sigma k) :=
              mul_le_mul_of_nonneg_left hBetaLe hCoeffNonneg
            simpa [mul_assoc, mul_left_comm, mul_comm] using hScaledBeta
  have hSecond : 2 * beta k ≤ 2 * (c * sigma k) := by
    gcongr
  calc
    bad k ≤ (5 / 2 : ℝ) * beta k * a k + 2 * beta k := hBadLe
    _ ≤ (5 / 2 : ℝ) * (c * sigma k) * Mtail + 2 * (c * sigma k) := by
          exact add_le_add hFirst hSecond
    _ = (((5 / 2 : ℝ) * Mtail + 2) * c) * sigma k := by
          ring

/-- Helper for Chapter05 Theorem 5.4.20: a nonnegative weighted error sequence whose local
contraction is controlled by a summable `sigma`-tail forces the associated weighted defect ratio
`ratio k = a k * theta k` to vanish at infinity. -/
theorem ratioTendstoZero_of_weightedContraction_local
    {a sigma beta theta ratio : ℕ → ℝ} {N : ℕ} {c : ℝ}
    (ha_nonneg : ∀ k : ℕ, 0 ≤ a k)
    (hSigmaNonneg : ∀ k : ℕ, 0 ≤ sigma k)
    (hThetaIcc : ∀ k : ℕ, theta k ∈ Set.Icc (0 : ℝ) 1)
    (hBetaNonneg : ∀ k : ℕ, 0 ≤ beta k)
    (hBetaLe : ∀ k : ℕ, beta k ≤ c * sigma k)
    (hCpos : 0 < c)
    (hLocalTail :
      ∀ k : ℕ, N ≤ k →
        a (k + 1) ≤
          (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
            2 * beta k)
    (hSigmaSum : Summable sigma)
    (hRatioEq : ∀ k : ℕ, ratio k = a k * theta k) :
    Tendsto ratio atTop (nhds 0) := by
  let delta : ℕ → ℝ := fun k ↦ (3 / 16 : ℝ) * a k * theta k ^ (2 : ℕ)
  let bad : ℕ → ℝ := fun k ↦ delta k - (a k - a (k + 1))
  have hRecTail :
      ∀ n : ℕ, a (n + N + 1) ≤
        (1 + ((5 / 2 : ℝ) * c) * sigma (n + N)) * a (n + N) + (2 * c) * sigma (n + N) := by
    intro n
    let k : ℕ := n + N
    have hkN : N ≤ k := Nat.le_add_left _ _
    have hLocal :
        a (k + 1) ≤
          (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
            2 * beta k := hLocalTail k hkN
    have hsqrt_le_one :
        Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) ≤ 1 := by
      have hθIcc := hThetaIcc k
      have hθSqLe : theta k ^ (2 : ℕ) ≤ 1 := by
        nlinarith [hθIcc.1, hθIcc.2]
      refine (Real.sqrt_le_iff).2 ?_
      constructor
      · positivity
      · nlinarith
    have hInner :
        Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k ≤
          1 + ((5 / 2 : ℝ) * c) * sigma k := by
      nlinarith [hsqrt_le_one, hBetaLe k]
    have hScaled :
        (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k ≤
          (1 + ((5 / 2 : ℝ) * c) * sigma k) * a k := by
      exact mul_le_mul_of_nonneg_right hInner (ha_nonneg k)
    have hTailBeta :
        2 * beta k ≤ (2 * c) * sigma k := by
      nlinarith [hBetaLe k]
    calc
      a (n + N + 1) = a (k + 1) := by
        simp [k, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      _ ≤
          (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
            2 * beta k := hLocal
      _ ≤ (1 + ((5 / 2 : ℝ) * c) * sigma k) * a k + (2 * c) * sigma k := by
            exact add_le_add hScaled hTailBeta
      _ = (1 + ((5 / 2 : ℝ) * c) * sigma (n + N)) * a (n + N) + (2 * c) * sigma (n + N) := by
            simp [k, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rcases
      weightedErrorEventuallyBounded_of_sigmaRecurrence_local
        (a := a)
        (sigma := sigma)
        (N := N)
        (c := c)
        ha_nonneg
        hSigmaNonneg
        hCpos
        hRecTail
        hSigmaSum with
    ⟨Mtail, hMtailNonneg, hMtail⟩
  let major : ℕ → ℝ := fun k ↦ (((5 / 2 : ℝ) * Mtail + 2) * c) * sigma k
  have hMajorNonneg : ∀ k : ℕ, 0 ≤ major k := by
    intro k
    dsimp [major]
    have hCoeffNonneg : 0 ≤ ((5 / 2 : ℝ) * Mtail + 2) * c := by
      have hInnerNonneg : 0 ≤ (5 / 2 : ℝ) * Mtail + 2 := by
        nlinarith
      exact mul_nonneg hInnerNonneg (le_of_lt hCpos)
    exact mul_nonneg hCoeffNonneg (hSigmaNonneg k)
  have hMajorSummable : Summable major := by
    simpa [major, mul_assoc, mul_left_comm, mul_comm] using
      hSigmaSum.mul_left ((((5 / 2 : ℝ) * Mtail + 2) * c))
  have hBadTail : ∀ᶠ k in atTop, bad k ≤ major k := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro k hk
    have hLocal :
        a (k + 1) ≤
          (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
            2 * beta k := hLocalTail k hk
    have hA_le : a k ≤ Mtail := hMtail k hk
    -- Keep the estimate on the `bad k ≤ major k` surface; expanding `bad` here triggers an
    -- unnecessary normalization to a different but equivalent inequality.
    simpa [major] using
      badTerm_le_major_of_tail_bound_local
        (hThetaIcc := hThetaIcc k)
        (hASqNonneg := ha_nonneg k)
        (hSigmaNonneg := hSigmaNonneg k)
        (hA_le := hA_le)
        (hBetaNonneg := hBetaNonneg k)
        (hBetaLe := hBetaLe k)
        (hLocal := hLocal)
        (hDeltaDef := by
          rfl)
        (hBadDef := by
          rfl)
  have hDeltaNonneg : ∀ k : ℕ, 0 ≤ delta k := by
    intro k
    dsimp [delta]
    exact mul_nonneg (mul_nonneg (by positivity) (ha_nonneg k)) (sq_nonneg (theta k))
  have hDeltaStep :
      ∀ k : ℕ, delta k = bad k + (a k - a (k + 1)) := by
    intro k
    dsimp [bad]
    ring
  have hDeltaSummable : Summable delta := by
    exact
      Chapter05Theorem5420Convergence.summable_of_nonneg_of_eventually_le_add_telescoping
        delta
        a
        bad
        major
        hDeltaNonneg
        ha_nonneg
        hDeltaStep
        hBadTail
        hMajorNonneg
        hMajorSummable
  have hDeltaZero : Tendsto delta atTop (nhds 0) := hDeltaSummable.tendsto_atTop_zero
  have hRatioSqTail :
      ∀ᶠ k in atTop, ratio k ^ (2 : ℕ) ≤ ((16 / 3 : ℝ) * Mtail) * delta k := by
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro k hk
    have hA_le : a k ≤ Mtail := hMtail k hk
    exact
      ratioSq_le_scaledDelta_of_bound_local
        (hRatioEq := hRatioEq)
        (hDeltaDef := by
          intro j
          rfl)
        (ha_nonneg := ha_nonneg)
        (k := k)
        hA_le
  have hScaledDeltaZero :
      Tendsto (fun k ↦ ((16 / 3 : ℝ) * Mtail) * delta k) atTop (nhds 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hDeltaZero.const_mul ((16 / 3 : ℝ) * Mtail)
  have hRatioSqZero :
      Tendsto (fun k ↦ ratio k ^ (2 : ℕ)) atTop (nhds 0) := by
    exact squeeze_zero' (Eventually.of_forall fun k ↦ by positivity) hRatioSqTail hScaledDeltaZero
  have hRatioNonneg : ∀ k : ℕ, 0 ≤ ratio k := by
    intro k
    rw [hRatioEq k]
    exact mul_nonneg (ha_nonneg k) (hThetaIcc k).1
  have hSqrt :
      Tendsto (fun k ↦ Real.sqrt (ratio k ^ (2 : ℕ))) atTop (nhds 0) := by
    have hSqrt0 : Tendsto (fun x : ℝ ↦ Real.sqrt x) (nhds 0) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto
    have hSqrtComp :
        Tendsto ((fun x : ℝ ↦ Real.sqrt x) ∘ fun k ↦ ratio k ^ (2 : ℕ)) atTop (nhds 0) :=
      hSqrt0.comp hRatioSqZero
    convert hSqrtComp using 1
    ext k
    rfl
  have hRewrite :
      (fun k ↦ Real.sqrt (ratio k ^ (2 : ℕ))) = ratio := by
    ext k
    rw [show ratio k ^ (2 : ℕ) = ratio k ^ 2 by rfl, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (hRatioNonneg k)
  simpa [hRewrite] using hSqrt

/-- Helper for Chapter05 Theorem 5.4.20: once a linearly convergent DFP run carries the
witness-supplied ball and weighted-tube data at every stage, the transported weighted defect
ratio tends to zero. -/
theorem weightedDefectRatio_tendstoZero_of_linear_support
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (hlinear : LinearlyConvergesTo A.x h.xStar)
    {ρ deltaTube : ℝ}
    (hρ_le : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hdeltaTube : deltaTube ≤ (1 / 16 : ℝ))
    (hStages :
      ∀ k : ℕ, A.x k ∈ Metric.ball h.xStar ρ ∧ A.x (k + 1) ∈ Metric.ball h.xStar ρ)
    (hTube :
      ∀ k : ℕ,
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (A.B k - dfpReferenceHessian h) ≤
          deltaTube) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    Tendsto
      (fun k ↦
        ‖Matrix.toEuclideanLin ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
            (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k))‖ /
          ‖Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)‖)
      atTop
      (nhds 0) := by
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  let a : ℕ → ℝ := fun k ↦ dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar)
  let sigma : ℕ → ℝ := fun k ↦ dfpSigma (A.x k) (A.x (k + 1)) h.xStar
  let beta : ℕ → ℝ := fun k ↦ ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * sigma k
  let theta : ℕ → ℝ := fun k ↦
    Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) (A.x (k + 1) - A.x k)
  let ratio : ℕ → ℝ := fun k ↦
    ‖Matrix.toEuclideanLin ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
        (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k))‖ /
      ‖Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)‖
  let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
  let c : ℝ := c0 + 1
  rcases linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear with ⟨_hx_tendsto, hx_sum⟩
  have hSigmaNonneg : ∀ k : ℕ, 0 ≤ sigma k := by
    intro k
    dsimp [sigma, dfpSigma]
    positivity
  have hASqNonneg : ∀ k : ℕ, 0 ≤ a k := by
    intro k
    dsimp [a, dfpSqrtWeightedMatrixNorm]
    exact norm_nonneg _
  have hThetaIcc : ∀ k : ℕ, theta k ∈ Set.Icc (0 : ℝ) 1 := by
    intro k
    -- The older guarded-angle owner already gives the `[0, 1]` package we need on this surface.
    simpa [theta, Gstar] using
      (dfpErrorAngle_mem_Icc_local
        Gstar
        (A.B k)
        (A.x (k + 1) - A.x k))
  have hBetaLe : ∀ k : ℕ, beta k ≤ c * sigma k := by
    intro k
    -- Replace the exact local coefficient `βk` by the fixed multiplier `c = c0 + 1`.
    have hPkg :
        beta k ≤ c * sigma k ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
      simpa [beta, sigma, c0, c, S] using betaBoundBySigmaMultiplier_local h A k
    exact hPkg.1
  have hCpos : 0 < c := by
    have hPkg :
        beta 0 ≤ c * sigma 0 ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
      simpa [beta, sigma, c0, c, S] using betaBoundBySigmaMultiplier_local h A 0
    exact hPkg.2.1
  have hBetaNonneg : ∀ k : ℕ, 0 ≤ beta k := by
    intro k
    dsimp [beta]
    exact mul_nonneg (mul_nonneg (by positivity) h.gamma_nonneg) (hSigmaNonneg k)
  have hSigmaSum : Summable sigma := by
    exact Chapter05Theorem5420Convergence.dfpSigma_summable_of_summableErrorNorm hx_sum
  have hLocalTail :
      ∀ k : ℕ, 0 ≤ k →
        a (k + 1) ≤
          (Real.sqrt (1 - (3 / 8 : ℝ) * theta k ^ (2 : ℕ)) + (5 / 2 : ℝ) * beta k) * a k +
            2 * beta k := by
    intro k _hk
    rcases hStages k with ⟨hxk, hxk1⟩
    -- Reuse the witness-local weighted contraction at the current stage of the chosen run.
    simpa [a, beta, theta, sigma, Gstar, S,
      Chapter05Theorem5420LocalContraction.dfpErrorAngle] using
      dfpWeightedErrorContractionOnBall_local
        (h := h)
        (A := A)
        (k := k)
        hρ_le
        hβ
        hxk
        hxk1
        hdeltaTube
        (hTube k)
  have hRatioEq :
      ∀ k : ℕ, ratio k = a k * theta k := by
    intro k
    -- Rewrite the explicit weighted defect ratio as the weighted norm times the guarded angle.
    simpa [ratio, a, theta, Gstar, S] using
      (Chapter05Theorem5420LocalContraction.weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
        Gstar
        (A.B k)
        (A.x (k + 1) - A.x k)).symm
  simpa [ratio] using
    ratioTendstoZero_of_weightedContraction_local
      (a := a)
      (sigma := sigma)
      (beta := beta)
      (theta := theta)
      (ratio := ratio)
      (N := 0)
      (c := c)
      hASqNonneg
      hSigmaNonneg
      hThetaIcc
      hBetaNonneg
      hBetaLe
      hCpos
      hLocalTail
      hSigmaSum
      hRatioEq

end Chapter05Theorem5420LocalContraction

end Chapter05Theorem5420
