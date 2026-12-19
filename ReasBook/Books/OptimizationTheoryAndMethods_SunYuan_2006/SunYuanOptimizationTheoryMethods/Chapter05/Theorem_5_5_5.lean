/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_17
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_10
import SunYuanOptimizationTheoryMethods.Chapter05.Exercise_5_3
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_5_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_5_5.SpectrumTransport
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import ReasLib.LinearAlgebra.Matrix.Dual
import Mathlib.Tactic.Recall

open Matrix
open Module.End
open scoped MatrixOrder

noncomputable section

-- Semantic recall: mathlib exposes the canonical ordered Hermitian eigenvalue API as
-- `Matrix.IsHermitian.eigenvalues₀`. Since Theorem 5.5.5 is an ordered-eigenvalue statement for
-- the representative specialization `ssvmInverseUpdate R r r φ γ`, this item states its
-- interlacing conclusions on that canonical owner, using `Fin.cast` only to transport between
-- the visible `Fin n` indexing in the source and mathlib's hidden-cardinality indexing.

section

variable {n : ℕ}

/-- Helper for Chapter05 Theorem 5.5.5: scaling `R` by `γ` scales the self-curvature
denominator `dotProduct r (R.mulVec r)` by the same factor. -/
lemma dotProduct_self_scaled_mulVec
    {R : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) (γ : ℝ) :
    dotProduct r ((γ • R).mulVec r) = γ * dotProduct r (R.mulVec r) := by
  -- Move the scalar through `mulVec`, then through the real dot product.
  simp [Matrix.smul_mulVec, dotProduct_smul]

/-- Helper for Chapter05 Theorem 5.5.5: strict positivity of the self-curvature denominator is
preserved when `R` is scaled by a positive real `γ`. -/
lemma scaledSelfCurvature_pos {R : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) {γ : ℝ}
    (hγ : 0 < γ) (hrRr : 0 < dotProduct r (R.mulVec r)) :
    0 < dotProduct r ((γ • R).mulVec r) := by
  -- Rewrite the denominator through the scaling lemma and use positivity of both factors.
  rw [dotProduct_self_scaled_mulVec]
  exact mul_pos hγ hrRr

/-- Helper for Chapter05 Theorem 5.5.5: the `γ`-scaled self-update is exactly the `γ = 1`
self-update formed from the scaled matrix `γ • R`. -/
lemma ssvmInverseUpdate_self_one_eq_self_scaled
    {R : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) (φ γ : ℝ) :
    ssvmInverseUpdate (γ • R) r r φ 1 = ssvmInverseUpdate R r r φ γ := by
  by_cases hγ : γ = 0
  · -- When `γ = 0`, both updates collapse to the same rank-one secant term.
    subst hγ
    ext i j
    simp [ssvmInverseUpdate_eq, ssvmCorrectionVector, Broyden.selfScalingCorrection]
  · -- For `γ ≠ 0`, expand both updates and clear the scalar inverse introduced by the scaled
    -- denominator `dotProduct r ((γ • R).mulVec r)`.
    ext i j
    simp [ssvmInverseUpdate_eq, ssvmCorrectionVector, Broyden.selfScalingCorrection, Matrix.smul_mulVec, smul_smul, hγ]
    field_simp [dotProduct_self_scaled_mulVec, hγ]

/-- Helper for Chapter05 Theorem 5.5.5: the unscaled self-update `ssvmInverseUpdate S r r φ 1`
always has the distinguished real eigenvalue `1`. -/
lemma ssvmInverseUpdate_self_one_hasEigenvalue_one
    {S : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) {φ : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    Module.End.HasEigenvalue ((ssvmInverseUpdate S r r φ 1).toLin') 1 := by
  -- Use the secant vector `r` itself as the explicit eigenspace witness.
  apply Module.End.hasEigenvalue_of_hasEigenvector
  refine ⟨?_, ?_⟩
  · -- Translate the matrix-vector fixed-point computation to the linear-map eigenspace API.
    rw [Module.End.mem_eigenspace_iff]
    ext i
    simp [Matrix.toLin'_apply', ssvmInverseUpdate_eq, ssvmCorrectionVector, Broyden.selfScalingCorrection, Matrix.vecMulVec_mulVec]
    -- Route correction: rewrite the transposed dot product once before clearing denominators.
    rw [dotProduct_comm (S *ᵥ r.ofLp) r.ofLp]
    field_simp [hrr, hrSr]
    ring_nf
  · -- A nonzero norm denominator forces the candidate eigenvector `r` to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]

/-- Helper for Chapter05 Theorem 5.5.5: in the self-update setting, the SSVM correction vector is
orthogonal to the distinguished secant direction `r`. -/
lemma ssvmCorrectionVector_self_dot_eq_zero
    {S : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    dotProduct r (ssvmCorrectionVector S r r) = 0 := by
  -- Expand the self-correction vector once and cancel the two reciprocal secant factors.
  rw [ssvmCorrectionVector_eq]
  simp [dotProduct_sub, dotProduct_smul, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  field_simp [hrr, hrSr]
  ring

/-- Helper for Chapter05 Theorem 5.5.5: in the self-update setting, the SSVM correction
rank-one term vanishes on the secant direction `r`. -/
lemma ssvmCorrectionRankOne_self_mulVec_eq_zero
    {S : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    (Matrix.vecMulVec (ssvmCorrectionVector S r r) (ssvmCorrectionVector S r r)).mulVec r = 0 := by
  -- The outer-product term acts by the correction-vector self-dot-product against `r`, which is
  -- zero by the orthogonality lemma above.
  ext i
  simp [Matrix.vecMulVec_mulVec, ssvmCorrectionVector_self_dot_eq_zero, dotProduct_comm,
    hrr, hrSr]

/-- Helper for Chapter05 Theorem 5.5.5: at `γ = 1`, the self-SSVM update fixes the secant
direction `r` itself. -/
lemma ssvmInverseUpdate_self_one_mulVec_eq_self
    {S : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) {φ : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    (ssvmInverseUpdate S r r φ 1).mulVec r = r := by
  have hDfp : (dfpInverseUpdate S r r).mulVec r = r := dfpInverseUpdate_mulVec S r r hrr hrSr
  have hCorrection :
      ((φ * dotProduct r (S.mulVec r)) •
          Matrix.vecMulVec (ssvmCorrectionVector S r r) (ssvmCorrectionVector S r r)).mulVec r =
        0 := by
    -- The SSVM correction term disappears on `r` because the correction direction is orthogonal
    -- to `r`.
    rw [Matrix.smul_mulVec, ssvmCorrectionRankOne_self_mulVec_eq_zero r hrr hrSr, smul_zero]
  -- Expand the `γ = 1` owner, use the exact DFP secant equation on `r`, and cancel the vanished
  -- correction term.
  calc
    (ssvmInverseUpdate S r r φ 1).mulVec r
        = (dfpInverseUpdate S r r +
            (φ * dotProduct r (S.mulVec r)) •
              Matrix.vecMulVec (ssvmCorrectionVector S r r) (ssvmCorrectionVector S r r)).mulVec
            r := by
              simp [ssvmInverseUpdate_eq_dfpInverseUpdate_add]
    _ = (dfpInverseUpdate S r r).mulVec r +
          (((φ * dotProduct r (S.mulVec r)) •
              Matrix.vecMulVec (ssvmCorrectionVector S r r) (ssvmCorrectionVector S r r)).mulVec
            r) := by
          simp [Matrix.add_mulVec]
    _ = r + 0 := by rw [hDfp, hCorrection]
    _ = r := by simp

/-- Helper for Chapter05 Theorem 5.5.5: the general self-scaling SSVM update also carries the
distinguished eigenvalue `1`, obtained by transporting the `γ = 1` witness to the scaled owner
`γ • R`. -/
lemma ssvmInverseUpdate_self_hasEigenvalue_one
    {R : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) {φ γ : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) (hγ : 0 < γ) :
    Module.End.HasEigenvalue ((ssvmInverseUpdate R r r φ γ).toLin') 1 := by
  have hScaledCurvature :
      dotProduct r ((γ • R).mulVec r) ≠ 0 :=
    (scaledSelfCurvature_pos r hγ hrRr).ne'
  -- Rewrite the `γ`-update to the `γ = 1` update of the scaled matrix and reuse the explicit
  -- eigenvector witness there.
  rw [← ssvmInverseUpdate_self_one_eq_self_scaled r φ γ]
  exact ssvmInverseUpdate_self_one_hasEigenvalue_one r hrr hScaledCurvature

/-- Helper for Chapter05 Theorem 5.5.5: the distinguished eigenvalue `1` appears as one of the
ordered Hermitian eigenvalues of the `γ = 1` self-update. -/
lemma ssvmInverseUpdate_self_one_exists_eigenvalue_one_index
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin n)) (φ : ℝ)
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    let hSφ : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hS r φ 1
    ∃ t : Fin (Fintype.card (Fin n)), hSφ.eigenvalues₀ t = 1 := by
  let hSφ : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  have hEigOne :
      Module.End.HasEigenvalue ((ssvmInverseUpdate S r r φ 1).toLin') 1 :=
    ssvmInverseUpdate_self_one_hasEigenvalue_one r hrr hrSr
  have hOneSpec : (1 : ℝ) ∈ spectrum ℝ (ssvmInverseUpdate S r r φ 1) := by
    -- Translate the explicit `HasEigenvalue` witness to the real spectrum of the updated owner.
    simpa using
      (show (1 : ℝ) ∈ spectrum ℝ ((ssvmInverseUpdate S r r φ 1).toLin') from
        hasEigenvalue_iff_mem_spectrum.mp hEigOne)
  have hOneRange : (1 : ℝ) ∈ Set.range hSφ.eigenvalues₀ := by
    rcases (show (1 : ℝ) ∈ Set.range hSφ.eigenvalues by
        simpa [hSφ.spectrum_real_eq_range_eigenvalues] using hOneSpec) with ⟨t, ht⟩
    refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm t, ?_⟩
    simpa [Matrix.IsHermitian.eigenvalues] using ht
  rcases hOneRange with ⟨t, ht⟩
  -- Return the ordered index witnessing that the updated matrix really has eigenvalue `1`.
  exact ⟨t, ht⟩

/-- Helper for Chapter05 Theorem 5.5.5: after scaling the Hermitian owner by a positive `γ`,
the `γ = 1` self-update still has an ordered eigenvalue equal to `1`. -/
lemma ssvmInverseUpdate_self_scaled_exists_eigenvalue_one_index
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (φ : ℝ) {γ : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) (hγ : 0 < γ) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    ∃ t : Fin (Fintype.card (Fin n)), hRφ.eigenvalues₀ t = 1 := by
  let S : Matrix (Fin n) (Fin n) ℝ := γ • R
  have hS : S.IsHermitian := by
    -- Positive real scaling preserves Hermitian symmetry of the owner.
    have hRsymm : R.IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR
    simpa [S, Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  have hScaledCurvature :
      0 < dotProduct r (S.mulVec r) :=
    scaledSelfCurvature_pos r hγ hrRr
  let hSφ : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  -- Rewrite the scaled owner once and reuse the generic ordered eigenvalue-`1` witness.
  simpa [S, hSφ] using
    ssvmInverseUpdate_self_one_exists_eigenvalue_one_index
      hS r φ hrr hScaledCurvature.ne'

/-- Helper for Chapter05 Theorem 5.5.5: the self-DFP endpoint on a Hermitian owner is Hermitian,
so its ordered eigenvalue API is available without reopening the Broyden endpoint transport in the
main theorem. -/
lemma dfpInverseUpdate_self_isHermitian
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin n)) :
    (dfpInverseUpdate S r r).IsHermitian := by
  -- Route correction: specialize the symmetric Broyden endpoint once, then convert back to the
  -- Hermitian owner expected by the ordered eigenvalue API.
  have hSsymm : S.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hS
  have hDsymm : (dfpInverseUpdate S r r).IsSymm := by
    simpa [broydenClassInverseUpdate_zero] using
      broydenClassInverseUpdate_isSymm hSsymm r r (0 : ℝ)
  simpa [Matrix.isHermitian_iff_isSymm] using hDsymm

/-- Helper for Chapter05 Theorem 5.5.5: the self-BFGS endpoint on a Hermitian owner is Hermitian,
using the established `φ = 1`, `γ = 1` SSVM specialization. -/
lemma bfgsInverseUpdate_self_isHermitian
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    (bfgsInverseUpdate S r r).IsHermitian := by
  -- Rewrite the endpoint once to the already Hermitian SSVM `φ = 1` owner.
  rw [← ssvmInverseUpdate_self_one_eq_bfgsInverseUpdate hS r hrSr]
  exact
    (ssvmInverseUpdate_self_one_isHermitian hS r 1)

/-- Helper for Chapter05 Theorem 5.5.5: the self-DFP endpoint already carries an ordered
eigenvalue equal to `1`. -/
lemma dfpInverseUpdate_self_exists_eigenvalue_one_index
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
    ∃ t : Fin (Fintype.card (Fin n)), hD.eigenvalues₀ t = 1 := by
  let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
  have hDfpEq : ssvmInverseUpdate S r r 0 1 = dfpInverseUpdate S r r := by
    -- The `φ = 0`, `γ = 1` SSVM specialization is exactly the DFP endpoint.
    ext i j
    simp [ssvmInverseUpdate_eq_dfpInverseUpdate_add]
  -- Rewrite to the already proved SSVM eigenvalue-`1` witness and transport back to the DFP
  -- endpoint.
  simpa [hD, hDfpEq] using
    (ssvmInverseUpdate_self_one_exists_eigenvalue_one_index hS r 0 hrr hrSr)

/-- Helper for Chapter05 Theorem 5.5.5: the self-BFGS endpoint already carries an ordered
eigenvalue equal to `1`. -/
lemma bfgsInverseUpdate_self_exists_eigenvalue_one_index
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0) :
    let hB : (bfgsInverseUpdate S r r).IsHermitian :=
      bfgsInverseUpdate_self_isHermitian hS r hrSr
    ∃ t : Fin (Fintype.card (Fin n)), hB.eigenvalues₀ t = 1 := by
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r hrSr
  -- Rewrite the BFGS endpoint once to the `φ = 1` SSVM owner and reuse the existing witness.
  simpa [hB, ssvmInverseUpdate_self_one_eq_bfgsInverseUpdate hS r hrSr] using
    (ssvmInverseUpdate_self_one_exists_eigenvalue_one_index hS r 1 hrr hrSr)

/-- Helper for Chapter05 Theorem 5.5.5: in an antitone ordered sequence, a lower bound at the
last entry propagates to every entry. -/
lemma allEntries_ge_one_of_last_ge_one_of_antitone
    {μ : Fin n → ℝ} (hn : 0 < n) (hμAnti : Antitone μ)
    (hLast : 1 ≤ μ ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) :
    ∀ i : Fin n, 1 ≤ μ i := by
  intro i
  -- Every index precedes the last index, so antitonicity pushes the last lower bound upward.
  have hiLast : i ≤ ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ := by
    exact show i.1 ≤ n - 1 from Nat.le_pred_of_lt i.isLt
  exact le_trans hLast (hμAnti hiLast)

/-- Helper for Chapter05 Theorem 5.5.5: in an antitone ordered sequence, an upper bound at the
first entry propagates to every entry. -/
lemma allEntries_le_one_of_first_le_one_of_antitone
    {μ : Fin n → ℝ} (hn : 0 < n) (hμAnti : Antitone μ)
    (hFirst : μ ⟨0, hn⟩ ≤ 1) :
    ∀ i : Fin n, μ i ≤ 1 := by
  intro i
  -- Every index follows the first index, so antitonicity pushes the first upper bound downward.
  have hFirstLe : (⟨0, hn⟩ : Fin n) ≤ i := by
    exact show 0 ≤ i.1 from Nat.zero_le _
  exact (hμAnti hFirstLe).trans hFirst

/-- Helper for Chapter05 Theorem 5.5.5: if an antitone ordered sequence stays above `1` and one
entry is exactly `1`, then the last ordered entry must be `1`. -/
lemma lastEntry_eq_one_of_exists_eq_one_of_lowerBound
    {μ : Fin n → ℝ} (hn : 0 < n) (hμAnti : Antitone μ)
    (hLower : ∀ i : Fin n, 1 ≤ μ i) (hOne : ∃ t : Fin n, μ t = 1) :
    μ ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ = 1 := by
  rcases hOne with ⟨t, ht⟩
  apply le_antisymm
  · -- The last ordered entry sits below every earlier entry, including the witness with value `1`.
    have htLast : t ≤ ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ := by
      exact show t.1 ≤ n - 1 from Nat.le_pred_of_lt t.isLt
    calc
      μ ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ ≤ μ t := hμAnti htLast
      _ = 1 := ht
  · -- The standing lower bound already gives the reverse inequality at the last index.
    exact hLower ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩

/-- Helper for Chapter05 Theorem 5.5.5: if an antitone ordered sequence stays below `1` and one
entry is exactly `1`, then the first ordered entry must be `1`. -/
lemma firstEntry_eq_one_of_exists_eq_one_of_upperBound
    {μ : Fin n → ℝ} (hn : 0 < n) (hμAnti : Antitone μ)
    (hUpper : ∀ i : Fin n, μ i ≤ 1) (hOne : ∃ t : Fin n, μ t = 1) :
    μ ⟨0, hn⟩ = 1 := by
  rcases hOne with ⟨t, ht⟩
  apply le_antisymm
  · -- The standing upper bound already gives the `≤ 1` half at the first index.
    exact hUpper ⟨0, hn⟩
  · -- Antitonicity pushes the witness value `1` back to the first ordered position.
    have hFirstLe : (⟨0, hn⟩ : Fin n) ≤ t := by
      exact show 0 ≤ t.1 from Nat.zero_le _
    calc
      1 = μ t := ht.symm
      _ ≤ μ ⟨0, hn⟩ := hμAnti hFirstLe

/-- Helper for Chapter05 Theorem 5.5.5: if an antitone ordered sequence crosses the level `1`
between adjacent entries and some entry equals `1`, then one of those two crossing entries is
already exactly `1`. -/
lemma crossingPairEqOne_of_existsOne
    {μ : Fin n → ℝ} (hμAnti : Antitone μ) (k : ℕ) (hk : k + 1 < n)
    (hTop : 1 ≤ μ ⟨k, Nat.lt_of_succ_lt hk⟩) (hBottom : μ ⟨k + 1, hk⟩ ≤ 1)
    (hOne : ∃ t : Fin n, μ t = 1) :
    μ ⟨k, Nat.lt_of_succ_lt hk⟩ = 1 ∨ μ ⟨k + 1, hk⟩ = 1 := by
  rcases hOne with ⟨t, ht⟩
  by_cases htk : t.1 ≤ k
  · -- If the witness lies on or before the upper crossing index, antitonicity squeezes `μ k`
    -- between `1` and the witness value.
    left
    have htk' : t ≤ ⟨k, Nat.lt_of_succ_lt hk⟩ := htk
    apply le_antisymm
    · exact le_trans (hμAnti htk') (by simp [ht])
    · exact hTop
  · -- Otherwise the witness lies at or after the lower crossing index, so the lower crossing
    -- entry is squeezed between the witness value and the standing upper bound `≤ 1`.
    right
    have hkt : k + 1 ≤ t.1 := by
      omega
    have hkt' : (⟨k + 1, hk⟩ : Fin n) ≤ t := hkt
    apply le_antisymm
    · exact hBottom
    · exact le_trans (by simp [ht]) (hμAnti hkt')

/-- Helper for Chapter05 Theorem 5.5.5: if an antitone ordered sequence has an entry equal to `1`
on or to the right of a given slot, then that slot is already at least `1`. -/
lemma one_le_of_existsEqOne_toRight
    {μ : Fin n → ℝ} (hμAnti : Antitone μ) (k : Fin n)
    (hOne : ∃ t : Fin n, k ≤ t ∧ μ t = 1) :
    1 ≤ μ k := by
  rcases hOne with ⟨t, hkt, ht⟩
  -- Antitonicity transports the witness value `1` from the right back to the chosen slot.
  calc
    1 = μ t := ht.symm
    _ ≤ μ k := hμAnti hkt

/-- Helper for Chapter05 Theorem 5.5.5: once the visible lower-endpoint interlacing inequalities
are known, the remaining bottom-insertion bookkeeping is purely order-theoretic. -/
lemma bottomInsertionCase_of_interlacing
    {refVals μ : Fin n → ℝ} (hn : 0 < n) (hRefAnti : Antitone refVals) (hμAnti : Antitone μ)
    (hLast : 1 ≤ refVals ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hμLower : ∀ i : Fin n, 1 ≤ μ i) (hOne : ∃ t : Fin n, μ t = 1)
    (hInterlace : ∀ i : ℕ, ∀ hi : i + 1 < n,
      refVals ⟨i + 1, hi⟩ ≤ μ ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
        μ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩) :
    μ ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩ = 1 ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        1 ≤ refVals ⟨i + 1, hi⟩ ∧
          refVals ⟨i + 1, hi⟩ ≤ μ ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
            μ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  have hRefLower : ∀ i : Fin n, 1 ≤ refVals i := by
    -- The last lower bound on the antitone reference sequence propagates to every slot.
    simpa using allEntries_ge_one_of_last_ge_one_of_antitone hn hRefAnti hLast
  refine ⟨?_, ?_⟩
  · -- Once the updated sequence stays above `1`, the eigenvalue-`1` witness must sit at the last
    -- ordered slot.
    simpa using lastEntry_eq_one_of_exists_eq_one_of_lowerBound hn hμAnti hμLower hOne
  · intro i hi
    rcases hInterlace i hi with ⟨hLower, hUpper⟩
    -- The visible inequalities are already known; only the propagated `1 ≤ λ_(i+1)` bound is new.
    exact ⟨hRefLower ⟨i + 1, hi⟩, hLower, hUpper⟩

/-- Helper for Chapter05 Theorem 5.5.5: once the visible upper-endpoint interlacing inequalities
are known, the remaining top-insertion bookkeeping is purely order-theoretic. -/
lemma topInsertionCase_of_interlacing
    {refVals μ : Fin n → ℝ} (hn : 0 < n) (hRefAnti : Antitone refVals) (hμAnti : Antitone μ)
    (hFirst : refVals ⟨0, hn⟩ ≤ 1) (hμUpper : ∀ i : Fin n, μ i ≤ 1)
    (hOne : ∃ t : Fin n, μ t = 1)
    (hInterlace : ∀ i : ℕ, ∀ hi : i + 1 < n,
      refVals ⟨i + 1, hi⟩ ≤ μ ⟨i + 1, hi⟩ ∧
        μ ⟨i + 1, hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩) :
    μ ⟨0, hn⟩ = 1 ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        refVals ⟨i + 1, hi⟩ ≤ μ ⟨i + 1, hi⟩ ∧
          μ ⟨i + 1, hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
            refVals ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ 1 := by
  have hRefUpper : ∀ i : Fin n, refVals i ≤ 1 := by
    -- The first upper bound on the antitone reference sequence propagates to every slot.
    simpa using allEntries_le_one_of_first_le_one_of_antitone hn hRefAnti hFirst
  refine ⟨?_, ?_⟩
  · -- Once the updated sequence stays below `1`, the eigenvalue-`1` witness must sit at the first
    -- ordered slot.
    simpa using firstEntry_eq_one_of_exists_eq_one_of_upperBound hn hμAnti hμUpper hOne
  · intro i hi
    rcases hInterlace i hi with ⟨hLower, hUpper⟩
    -- The visible inequalities are already known; only the propagated `λ_i ≤ 1` bound is new.
    exact ⟨hLower, hUpper, hRefUpper ⟨i, Nat.lt_of_succ_lt hi⟩⟩

/-- Helper for Chapter05 Theorem 5.5.5: after the visible crossing inequalities are established,
the remaining `μ_k = 1 ∨ μ_(k+1) = 1` conclusion is a pure order argument. -/
lemma crossingInsertionCase_of_interlacing
    {refVals μ : Fin n → ℝ} (hμAnti : Antitone μ) (k : ℕ) (hk : k + 1 < n)
    (hLeft : ∀ j : ℕ, ∀ hj : j + 1 < k + 1,
      refVals ⟨j + 1, Nat.lt_trans hj hk⟩ ≤
          μ ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩ ∧
        μ ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩ ≤
          refVals ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩)
    (hTop : 1 ≤ μ ⟨k, Nat.lt_of_succ_lt hk⟩)
    (hUpperAtCross : μ ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ refVals ⟨k, Nat.lt_of_succ_lt hk⟩)
    (hLowerAtCross : refVals ⟨k + 1, hk⟩ ≤ μ ⟨k + 1, hk⟩)
    (hBottom : μ ⟨k + 1, hk⟩ ≤ 1)
    (hRight : ∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
      refVals ⟨j + 1, hj_upper⟩ ≤ μ ⟨j + 1, hj_upper⟩ ∧
        μ ⟨j + 1, hj_upper⟩ ≤ refVals ⟨j, Nat.lt_of_succ_lt hj_upper⟩)
    (hOne : ∃ t : Fin n, μ t = 1) :
    (∀ j : ℕ, ∀ hj : j + 1 < k + 1,
      refVals ⟨j + 1, Nat.lt_trans hj hk⟩ ≤
          μ ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩ ∧
        μ ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩ ≤
          refVals ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ∧
      1 ≤ μ ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
        μ ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ refVals ⟨k, Nat.lt_of_succ_lt hk⟩ ∧
          refVals ⟨k + 1, hk⟩ ≤ μ ⟨k + 1, hk⟩ ∧
            μ ⟨k + 1, hk⟩ ≤ 1 ∧
              (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                refVals ⟨j + 1, hj_upper⟩ ≤ μ ⟨j + 1, hj_upper⟩ ∧
                  μ ⟨j + 1, hj_upper⟩ ≤ refVals ⟨j, Nat.lt_of_succ_lt hj_upper⟩) ∧
                (μ ⟨k, Nat.lt_of_succ_lt hk⟩ = 1 ∨ μ ⟨k + 1, hk⟩ = 1) := by
  refine ⟨hLeft, hTop, hUpperAtCross, hLowerAtCross, hBottom, hRight, ?_⟩
  -- The crossing witness is exactly the adjacent-pair squeeze already isolated above.
  exact crossingPairEqOne_of_existsOne hμAnti k hk hTop hBottom hOne

/-- Helper for Chapter05 Theorem 5.5.5: for an antitone real diagonal matrix, the ordered
Hermitian eigenvalues are exactly the diagonal entries. -/
lemma diagonalEigenvalues0_eq_at
    {m : ℕ} {d : Fin m → ℝ} (hd : Antitone d) (i : Fin m) :
    let hDiag : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
    hDiag.eigenvalues₀ (Fin.cast (by simp) i) = d i := by
  let hDiag : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have hList : List.ofFn hDiag.eigenvalues₀ = List.ofFn d := by
    -- Compare the sorted characteristic-polynomial roots of the diagonal matrix with the already
    -- sorted diagonal data.
    rw [← hDiag.sort_roots_charpoly_eq_eigenvalues₀]
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simpa [Fin.univ_val_map, Multiset.map_coe, List.map_ofFn, Function.comp_def,
        RCLike.ofReal_re, Multiset.coe_sort] using
        (List.mergeSort_eq_self ((· ≥ ·) : ℝ → ℝ → Prop) <|
          by simpa using hd.sortedGE_ofFn.pairwise)
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hSigma :
      (⟨Fintype.card (Fin m), hDiag.eigenvalues₀⟩ : Σ ii, Fin ii → ℝ) = ⟨m, d⟩ := by
    rw [← List.ofFn_inj']
    simpa [Fintype.card_fin] using hList
  obtain ⟨hcard, hfun⟩ := Fin.sigma_eq_iff_eq_comp_cast.mp hSigma
  -- Evaluate the extracted pointwise equality at the canonical `Fin.cast` index.
  simpa using congrFun hfun (Fin.cast (by simp) i)

/-- Helper for Chapter05 Theorem 5.5.5: in the ordered Hermitian eigenbasis of a real symmetric
matrix, applying the matrix scales each coordinate by the matching ordered eigenvalue. -/
private lemma hermitianEigenvectorBasis_repr_mulVec
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ)
    (j : Fin k) :
    hM.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ x)) j =
      hM.eigenvalues j *
        hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j := by
  -- Route correction: express the matrix action in the ordered Hermitian eigenbasis once, so the
  -- later signature-count argument can work directly with the shifted spectral weights.
  change
    hM.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ x)) j =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace
          ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j) *
        hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j
  simpa [Matrix.IsHermitian.eigenvectorBasis] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis_apply_self_apply
      finrank_euclideanSpace (WithLp.toLp 2 x)
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm j)

/-- Helper for Chapter05 Theorem 5.5.5: the quadratic form of a real Hermitian matrix is the sum
of its ordered eigenvalues weighted by the squared ordered eigenbasis coordinates. -/
private lemma dotProduct_mulVec_eq_sum_orderedEigenvalues
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ) :
    dotProduct x (M *ᵥ x) =
      ∑ j : Fin k,
        hM.eigenvalues j *
          (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
  -- Expand the quadratic form in the ordered orthonormal eigenbasis, then rewrite the second
  -- factor by the coordinate-wise eigenvector relation above.
  calc
    dotProduct x (M *ᵥ x) = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x)) := by
      simpa [dotProduct_comm] using
        (show inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x)) =
          dotProduct (M *ᵥ x) x by rfl).symm
    _ =
        ∑ j : Fin k,
          inner ℝ (WithLp.toLp 2 x) (hM.eigenvectorBasis j) *
            inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 (M *ᵥ x)) := by
      symm
      exact OrthonormalBasis.sum_inner_mul_inner hM.eigenvectorBasis
        (WithLp.toLp 2 x) (WithLp.toLp 2 (M *ᵥ x))
    _ =
        ∑ j : Fin k,
          hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            hM.eigenvectorBasis.repr (WithLp.toLp 2 (M *ᵥ x)) j := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [OrthonormalBasis.repr_apply_apply, real_inner_comm]
    _ =
        ∑ j : Fin k,
          hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j *
            (hM.eigenvalues j *
              hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [hermitianEigenvectorBasis_repr_mulVec hM x j]
    _ =
        ∑ j : Fin k,
          hM.eigenvalues j *
            (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      ring

/-- Helper for Chapter05 Theorem 5.5.5: the Euclidean norm is the sum of squared coordinates in
the ordered Hermitian eigenbasis. -/
private lemma dotProduct_self_eq_sum_orderedEigenvectorCoords
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (x : Fin k → ℝ) :
    dotProduct x x =
      ∑ j : Fin k, (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
  -- Expand the identity quadratic form in the ordered orthonormal eigenbasis and collapse the
  -- two conjugate coordinates into one square.
  calc
    dotProduct x x = inner ℝ (WithLp.toLp 2 x) (WithLp.toLp 2 x) := by
      rfl
    _ =
        ∑ j : Fin k,
          inner ℝ (WithLp.toLp 2 x) (hM.eigenvectorBasis j) *
            inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 x) := by
      symm
      exact OrthonormalBasis.sum_inner_mul_inner hM.eigenvectorBasis
        (WithLp.toLp 2 x) (WithLp.toLp 2 x)
    _ = ∑ j : Fin k, (hM.eigenvectorBasis.repr (WithLp.toLp 2 x) j) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      have hrepr :
          (hM.eigenvectorBasis.repr (WithLp.toLp 2 x)).ofLp j =
            inner ℝ (hM.eigenvectorBasis j) (WithLp.toLp 2 x) := by
        simpa using
          (OrthonormalBasis.repr_apply_apply hM.eigenvectorBasis (WithLp.toLp 2 x) j)
      rw [real_inner_comm, hrepr]
      ring

/-- Helper for Chapter05 Theorem 5.5.5: shifting a Hermitian owner by `t • 1` keeps the same
ordered eigenbasis and subtracts `t` from each spectral weight in the associated quadratic form. -/
private lemma shiftedHermitianQuadraticEquivalent
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (t : ℝ) :
    QuadraticMap.Equivalent
      ((((M - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ)))
      (QuadraticMap.weightedSumSquares ℝ fun j : Fin k ↦
        hM.eigenvalues j - t) := by
  classical
  let basis := hM.eigenvectorBasis
  let reprEquiv := basis.repr.toLinearEquiv
  let e : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    ((WithLp.linearEquiv 2 ℝ (Fin k → ℝ)).symm.trans reprEquiv).trans
      (WithLp.linearEquiv 2 ℝ (Fin k → ℝ))
  refine ⟨{ toLinearEquiv := e, map_app' := ?_ }⟩
  intro x
  -- Rewrite the shifted quadratic form as the spectral quadratic form minus `t * ‖x‖²`.
  calc
    QuadraticMap.weightedSumSquares ℝ
        (fun j : Fin k ↦
          hM.eigenvalues j - t) (e x) =
        ∑ j : Fin k,
          (hM.eigenvalues j - t) * (basis.repr (WithLp.toLp 2 x) j) ^ 2 := by
      simp [QuadraticMap.weightedSumSquares_apply, basis, e, pow_two, reprEquiv]
    _ = dotProduct x (M *ᵥ x) - t * dotProduct x x := by
      have hQuad := dotProduct_mulVec_eq_sum_orderedEigenvalues hM x
      have hNorm := dotProduct_self_eq_sum_orderedEigenvectorCoords hM x
      calc
        ∑ j : Fin k,
            (hM.eigenvalues j - t) * (basis.repr (WithLp.toLp 2 x) j) ^ 2 =
            ∑ j : Fin k,
              (hM.eigenvalues j *
                  (basis.repr (WithLp.toLp 2 x) j) ^ 2 -
                t * (basis.repr (WithLp.toLp 2 x) j) ^ 2) := by
              refine Finset.sum_congr rfl ?_
              intro j hj
              ring
        _ =
            ∑ j : Fin k,
              hM.eigenvalues j * (basis.repr (WithLp.toLp 2 x) j) ^ 2 -
              ∑ j : Fin k, t * (basis.repr (WithLp.toLp 2 x) j) ^ 2 := by
            rw [Finset.sum_sub_distrib]
        _ = dotProduct x (M *ᵥ x) - t * dotProduct x x := by
            have hScaled :
                ∑ j : Fin k, t * (basis.repr (WithLp.toLp 2 x) j) ^ 2 =
                  t * dotProduct x x := by
              rw [← Finset.mul_sum, ← hNorm]
            rw [← hQuad, hScaled]
    _ = ((((M - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ))) x := by
      -- Expand the shifted matrix action once and collect the `-t * ‖x‖²` term.
      simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', sub_eq_add_neg,
        Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]

/-- Helper for Chapter05 Theorem 5.5.5: after splitting a sum-indexed coordinate vector into its
left and right parts, the weighted sum of squares becomes the product quadratic form of the two
component weighted sums. -/
private def weightedSumSquares_sumArrow_equiv_prod
    {m : ℕ} (wL : Fin m → ℝ) (wR : Fin 1 → ℝ) :
    (QuadraticMap.weightedSumSquares ℝ (Sum.elim wL wR)).Equivalent
      ((QuadraticMap.weightedSumSquares ℝ wL).prod
        (QuadraticMap.weightedSumSquares ℝ wR)) :=
  ⟨{
    toLinearEquiv := LinearEquiv.sumArrowLequivProdArrow (Fin m) (Fin 1) ℝ ℝ
    map_app' := by
      -- Splitting a sum-indexed coordinate vector into left and right parts preserves the
      -- weighted-sum-of-squares expression term by term.
      simp [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply]
  }⟩

/-- Helper for Chapter05 Theorem 5.5.5: the positive signature of the shifted quadratic form of a
Hermitian owner counts the ordered eigenvalues strictly above the threshold `t`. -/
private lemma hermitianShift_sigPos_eq_card_gt
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (t : ℝ) :
    sigPos ((((M - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ))) =
      Set.ncard {j : Fin k | t < hM.eigenvalues j} := by
  -- Reduce the shifted Hermitian quadratic form to the weighted-sum-of-squares model supplied by
  -- the ordered spectral theorem.
  simpa [sub_pos] using
    (QuadraticForm.sigPos_of_equiv_weightedSumSquares
      (shiftedHermitianQuadraticEquivalent hM t))

/-- Helper for Chapter05 Theorem 5.5.5: the negative signature of the shifted quadratic form of a
Hermitian owner counts the ordered eigenvalues strictly below the threshold `t`. -/
private lemma hermitianShift_sigNeg_eq_card_lt
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (t : ℝ) :
    sigNeg ((((M - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin k → ℝ))) =
      Set.ncard {j : Fin k | hM.eigenvalues j < t} := by
  -- The strict-below count is the negative-signature counterpart of the previous theorem.
  simpa [sub_lt_zero] using
    (QuadraticForm.sigNeg_of_equiv_weightedSumSquares
      (shiftedHermitianQuadraticEquivalent hM t))

/-- Helper for Chapter05 Theorem 5.5.5: appending a zero last coordinate is an `ℝ`-linear map. -/
private def finSnocZeroLinearMap (m : ℕ) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) :=
  { toFun := fun x ↦ Fin.snoc x 0
    map_add' := by
      -- Zero-extension is coordinatewise, so it preserves addition.
      intro x y
      ext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp
      · simp
    map_smul' := by
      -- Zero-extension is coordinatewise, so it preserves scalar multiplication.
      intro a x
      ext i
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
      · simp
      · simp }

/-- Helper for Chapter05 Theorem 5.5.5: appending a zero last coordinate is injective. -/
private lemma finSnocZero_injective {m : ℕ} :
    Function.Injective (fun x : Fin m → ℝ ↦ @Fin.snoc m (fun _ ↦ ℝ) x 0) := by
  intro x y hxy
  funext i
  have hAt := congrFun hxy (Fin.castSucc i)
  simpa using hAt

/-- Helper for Chapter05 Theorem 5.5.5: the ambient quadratic form evaluated on `Fin.snoc x 0`
restricts to the unshifted `Fin.castSucc` principal compression. -/
private lemma castSuccPrincipalCompression_dotProduct_mulVec_eq
    {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (x : Fin m → ℝ) :
    dotProduct (@Fin.snoc m (fun _ ↦ ℝ) x 0)
        (A.mulVec (@Fin.snoc m (fun _ ↦ ℝ) x 0)) =
      dotProduct x ((A.submatrix Fin.castSucc Fin.castSucc).mulVec x) := by
  -- Expand the ambient quadratic form on the zero-extended vector; all terms touching the last
  -- coordinate vanish, leaving exactly the `Fin.castSucc` principal block.
  simp [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Fin.sum_univ_castSucc]

/-- Helper for Chapter05 Theorem 5.5.5: appending a zero last coordinate preserves the Euclidean
quadratic form of the identity matrix. -/
private lemma finSnocZero_dotProduct_self_eq
    {m : ℕ} (x : Fin m → ℝ) :
    dotProduct (@Fin.snoc m (fun _ ↦ ℝ) x 0) (@Fin.snoc m (fun _ ↦ ℝ) x 0) =
      dotProduct x x := by
  -- The final coordinate contributes zero, so the norm-square is unchanged.
  simp [dotProduct, Fin.sum_univ_castSucc]

/-- Helper for Chapter05 Theorem 5.5.5: the shifted quadratic form of a `Fin.castSucc` principal
compression is the shifted quadratic form of the ambient matrix evaluated on `Fin.snoc x 0`. -/
private lemma castSuccPrincipalCompression_shiftedQuadratic_eq
    {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (t : ℝ) (x : Fin m → ℝ) :
    ((((A.submatrix Fin.castSucc Fin.castSucc - t • 1).toQuadraticForm') :
        QuadraticForm ℝ (Fin m → ℝ))) x =
      ((((A - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin (m + 1) → ℝ)))
        (@Fin.snoc m (fun _ ↦ ℝ) x 0) := by
  -- Rewrite both shifted quadratic forms into the corresponding dot products, then use the
  -- principal-compression identity for the ambient matrix and the unchanged norm-square.
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply', Matrix.sub_mulVec, dotProduct_sub,
    scalarIdentity_dotProduct_mulVec, castSuccPrincipalCompression_dotProduct_mulVec_eq,
    finSnocZero_dotProduct_self_eq]

/-- Helper for Chapter05 Theorem 5.5.5: the `Fin.castSucc` principal compression of a Hermitian
matrix is Hermitian. -/
private lemma castSuccPrincipalCompression_isHermitian
    {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) :
    (A.submatrix Fin.castSucc Fin.castSucc).IsHermitian := by
  -- Hermitian symmetry is preserved by taking a principal submatrix.
  simpa using hA.submatrix Fin.castSucc

/-- Helper for Chapter05 Theorem 5.5.5: for Hermitian `A`, zero-extension transports positive and
negative definite subspaces of the shifted `Fin.castSucc` compression into the ambient shifted
quadratic form. -/
private lemma castSuccPrincipalCompressionShiftedSigBounds
    {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) (t : ℝ) :
    let C := A.submatrix Fin.castSucc Fin.castSucc
    sigPos ((((C - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin m → ℝ))) ≤
        sigPos ((((A - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin (m + 1) → ℝ))) ∧
      sigNeg ((((C - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin m → ℝ))) ≤
        sigNeg ((((A - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin (m + 1) → ℝ))) := by
  let C := A.submatrix Fin.castSucc Fin.castSucc
  let QC : QuadraticForm ℝ (Fin m → ℝ) :=
    (((C - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin m → ℝ))
  let QA : QuadraticForm ℝ (Fin (m + 1) → ℝ) :=
    (((A - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin (m + 1) → ℝ))
  let f := finSnocZeroLinearMap m
  have hf : Function.Injective f := by
    -- The zero-extension linear map has no kernel because the visible coordinates are unchanged.
    simpa [f, finSnocZeroLinearMap] using
      (finSnocZero_injective : Function.Injective fun x : Fin m → ℝ ↦ @Fin.snoc m (fun _ ↦ ℝ) x 0)
  obtain ⟨Vp, hVpFinrank, hVpPos⟩ := exists_finrank_eq_sigPos_and_posDef QC
  obtain ⟨Vn, hVnFinrank, hVnNeg⟩ := exists_finrank_eq_sigNeg_and_negDef QC
  let Wp : Submodule ℝ (Fin (m + 1) → ℝ) := Vp.map f
  let Wn : Submodule ℝ (Fin (m + 1) → ℝ) := Vn.map f
  have hWpPos : (QA.restrict Wp).PosDef := by
    -- Route correction: move a positive-definite subspace of the compression into the ambient
    -- shifted form by zero-extension, then rewrite the quadratic value on `Fin.snoc x 0`.
    intro y hy
    let e : Vp ≃ₗ[ℝ] Wp := Submodule.equivMapOfInjective f hf Vp
    let x : Vp := e.symm y
    have hxy : e x = y := by
      simpa [x, e] using LinearEquiv.apply_symm_apply e y
    have hx_ne : x ≠ 0 := by
      intro hx
      apply hy
      rw [← hxy, hx, LinearEquiv.map_zero]
    have hy_eq :
        (y : Fin (m + 1) → ℝ) = @Fin.snoc m (fun _ ↦ ℝ) (x : Fin m → ℝ) 0 := by
      -- The mapped subspace element is literally the zero-extension of its preimage.
      calc
        (y : Fin (m + 1) → ℝ) = ((e x : Wp) : Fin (m + 1) → ℝ) := by
          exact (congrArg Subtype.val hxy).symm
        _ = f (x : Fin m → ℝ) := rfl
        _ = @Fin.snoc m (fun _ ↦ ℝ) (x : Fin m → ℝ) 0 := rfl
    have hx_pos : 0 < (QC.restrict Vp) x := hVpPos x hx_ne
    have hy_pos : 0 < QA (y : Fin (m + 1) → ℝ) := by
      rw [hy_eq]
      rw [← castSuccPrincipalCompression_shiftedQuadratic_eq (A := A) (m := m) t (x := (x : Fin m → ℝ))]
      exact hx_pos
    simpa [QA, Wp] using hy_pos
  have hWnNeg : ((-QA).restrict Wn).PosDef := by
    -- Apply the same zero-extension transport to the negative-definite witness for the
    -- compression.
    intro y hy
    let e : Vn ≃ₗ[ℝ] Wn := Submodule.equivMapOfInjective f hf Vn
    let x : Vn := e.symm y
    have hxy : e x = y := by
      simpa [x, e] using LinearEquiv.apply_symm_apply e y
    have hx_ne : x ≠ 0 := by
      intro hx
      apply hy
      rw [← hxy, hx, LinearEquiv.map_zero]
    have hy_eq :
        (y : Fin (m + 1) → ℝ) = @Fin.snoc m (fun _ ↦ ℝ) (x : Fin m → ℝ) 0 := by
      -- The mapped subspace element is literally the zero-extension of its preimage.
      calc
        (y : Fin (m + 1) → ℝ) = ((e x : Wn) : Fin (m + 1) → ℝ) := by
          exact (congrArg Subtype.val hxy).symm
        _ = f (x : Fin m → ℝ) := rfl
        _ = @Fin.snoc m (fun _ ↦ ℝ) (x : Fin m → ℝ) 0 := rfl
    have hx_neg : 0 < ((-QC).restrict Vn) x := hVnNeg x hx_ne
    have hy_neg : 0 < (-QA) (y : Fin (m + 1) → ℝ) := by
      rw [hy_eq]
      have hx_neg' : QC (x : Fin m → ℝ) < 0 := by
        simpa [QC] using hx_neg
      have hy_neg' : QA (@Fin.snoc m (fun _ ↦ ℝ) (x : Fin m → ℝ) 0) < 0 := by
        rwa [← castSuccPrincipalCompression_shiftedQuadratic_eq (A := A) (m := m) t
          (x := (x : Fin m → ℝ))]
      simpa [QA] using hy_neg'
    simpa [QA, Wn] using hy_neg
  constructor
  · -- Compare against the ambient maximal positive signature using the transported witness.
    calc
      sigPos QC = Module.finrank ℝ Vp := by
        symm
        exact hVpFinrank
      _ = Module.finrank ℝ Wp := by
        simpa [Wp] using LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf Vp)
      _ ≤ sigPos QA := le_sigPos_of_posDef (Q := QA) hWpPos
  · -- Compare against the ambient maximal negative signature using the transported witness.
    calc
      sigNeg QC = Module.finrank ℝ Vn := by
        symm
        exact hVnFinrank
      _ = Module.finrank ℝ Wn := by
        simpa [Wn] using LinearEquiv.finrank_eq (Submodule.equivMapOfInjective f hf Vn)
      _ ≤ sigNeg QA := le_sigNeg_of_negDef (Q := QA) hWnNeg

/-- Helper for Chapter05 Theorem 5.5.5: on `Fin n`, the public `eigenvalues` indexing is just the
hidden `eigenvalues₀` list reindexed by the canonical `Fintype.equivOfCardEq`. -/
lemma eigenvalues_eq_eigenvalues0_cast
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) (i : Fin k) :
    hM.eigenvalues i = hM.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i) := by
  -- Route correction: use the canonical public/hidden bridge once, at the first point where the
  -- visible API is needed, and let later proofs reuse this single cast-normalization theorem.
  rfl

/-- Helper for Chapter05 Theorem 5.5.5: positive definiteness forces positivity of each hidden
ordered eigenvalue at the visible `Fin.cast` index. -/
private lemma posDefHiddenEigenvalues0_pos
    {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hSPosDef : S.PosDef) (i : Fin k) :
    0 < hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i) := by
  let j : Fin k := (Fintype.equivOfCardEq (Fintype.card_fin _)) (Fin.cast (by simp) i)
  have hEq :
      hSPosDef.isHermitian.eigenvalues j =
        hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i) := by
    simpa [j] using eigenvalues_eq_eigenvalues0_cast hSPosDef.isHermitian j
  exact hEq.symm ▸ (by simpa using hSPosDef.eigenvalues_pos j)

/-- Helper for Chapter05 Theorem 5.5.5: over `Fin k`, a finite threshold set can be read either
as a `Set.ncard` or as the cardinality of the corresponding `Finset.filter`. -/
private lemma finThresholdSet_ncard_eq_filterCard
    {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    Set.ncard {j : Fin k | P j} = (Finset.univ.filter P).card := by
  classical
  rw [Set.ncard_eq_toFinset_card]
  simp

/-- Helper for Chapter05 Theorem 5.5.5: threshold counts through the public Hermitian
`eigenvalues` API agree with the visible `Fin.cast` indexing of the ordered `eigenvalues₀` list. -/
private lemma hermitianThresholdCount_eq_hiddenFilterCard
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian)
    (R : ℝ → Prop) [DecidablePred R] :
    Set.ncard {j : Fin k | R (hM.eigenvalues j)} =
      (Finset.univ.filter fun j =>
        R (hM.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j))).card := by
  classical
  let hidden : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin k)))).symm
  let visible : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    { toFun := Fin.cast (Fintype.card_fin k).symm
      invFun := Fin.cast (Fintype.card_fin k)
      left_inv := by
        intro j
        simp
      right_inv := by
        intro j
        simp }
  let perm : Fin k ≃ Fin k := hidden.trans visible.symm
  have hcard :
      (Finset.univ.filter fun j => R (hM.eigenvalues₀ (hidden j))).card =
        (Finset.univ.filter fun j => R (hM.eigenvalues₀ (visible j))).card := by
    -- The hidden and visible index spellings differ by a permutation of `Fin k`.
    refine Finset.card_bij (fun j _ => perm j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [perm, hidden, visible] using hj
    · intro a b _ _ hab
      exact perm.injective hab
    · intro j hj
      refine ⟨perm.symm j, ?_, by simp [perm]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [perm, hidden, visible] using hj
  calc
    Set.ncard {j : Fin k | R (hM.eigenvalues j)} =
        Set.ncard {j : Fin k | R (hM.eigenvalues₀ (hidden j))} := by
      simp [Matrix.IsHermitian.eigenvalues, hidden]
    _ =
        (Finset.univ.filter fun j => R (hM.eigenvalues₀ (hidden j))).card := by
      exact finThresholdSet_ncard_eq_filterCard
        (P := fun j : Fin k => R (hM.eigenvalues₀ (hidden j)))
    _ =
        (Finset.univ.filter fun j => R (hM.eigenvalues₀ (visible j))).card :=
      hcard
    _ =
        (Finset.univ.filter fun j =>
          R (hM.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j))).card := by
      rfl

/-- Helper for Chapter05 Theorem 5.5.5: the visible `Fin.cast` indexing of the ordered Hermitian
eigenvalue list is antitone. -/
private lemma hiddenHermitianEigenvalues_antitone
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.IsHermitian) :
    Antitone (fun j : Fin k => hM.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j)) := by
  intro i j hij
  -- The visible `Fin.cast` indexing preserves the order needed by `eigenvalues₀_antitone`.
  simpa using hM.eigenvalues₀_antitone (by simpa using hij)

/-- Helper for Chapter05 Theorem 5.5.5: for a fixed Hermitian matrix, the ordered `eigenvalues₀`
list is independent of which proof of Hermitianity is used. -/
private lemma hermitianEigenvalues0_proofIrrel
    {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} {h₁ h₂ : M.IsHermitian}
    (i : Fin (Fintype.card (Fin k))) :
    h₁.eigenvalues₀ i = h₂.eigenvalues₀ i := by
  cases Subsingleton.elim h₁ h₂
  rfl

/-- Helper for Chapter05 Theorem 5.5.5: in an antitone tuple, at most `i` entries can lie
strictly above the value at index `i`. -/
private lemma antitoneStrictAboveCount_le
    {k : ℕ} {f : Fin k → ℝ} (hf : Antitone f) (i : Fin k) :
    (Finset.univ.filter fun j => f i < f j).card ≤ i := by
  -- If too many entries were strictly above `f i`, the tuple criterion would force the absurd
  -- inequality `f i < f i`.
  by_contra hcount
  have hlt : i < (Finset.univ.filter fun j => f i < f j).card := lt_of_not_ge hcount
  have hself :
      f i < f i :=
    (Tuple.lt_card_gt_iff_apply_gt_of_antitone
      (f := f) (a := f i) (j := i) hf).1 hlt
  exact (lt_irrefl (f i)) hself

/-- Helper for Chapter05 Theorem 5.5.5: in an antitone tuple, the non-strict threshold set at the
value of slot `i` already contains that slot. -/
private lemma antitoneSelf_lt_geCount
    {k : ℕ} {f : Fin k → ℝ} (hf : Antitone f) (i : Fin k) :
    i < (Finset.univ.filter fun j => f i ≤ f j).card := by
  -- Apply the tuple-cardinality criterion at the threshold `f i`.
  exact
    (Tuple.lt_card_ge_iff_apply_ge_of_antitone
      (f := f) (a := f i) (j := i) hf).2 le_rfl

/-- Helper for Chapter05 Theorem 5.5.5: the `Fin.castSucc` principal compression of a Hermitian
matrix satisfies the hidden ordered codimension-one Cauchy interlacing inequalities. -/
private lemma castSuccPrincipalCompressionOrderedInterlacing
    {m : ℕ} {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) (i : Fin m) :
    let C := A.submatrix Fin.castSucc Fin.castSucc
    let hC : C.IsHermitian := castSuccPrincipalCompression_isHermitian hA
    hA.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hC.eigenvalues₀ (Fin.cast (by simp) i) ∧
      hC.eigenvalues₀ (Fin.cast (by simp) i) ≤
        hA.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  let C := A.submatrix Fin.castSucc Fin.castSucc
  let hC : C.IsHermitian := castSuccPrincipalCompression_isHermitian hA
  let fA : Fin (m + 1) → ℝ := fun j =>
    hA.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm j)
  let fC : Fin m → ℝ := fun j =>
    hC.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
  have hAanti : Antitone fA := hiddenHermitianEigenvalues_antitone hA
  have hCanti : Antitone fC := hiddenHermitianEigenvalues_antitone hC
  constructor
  · let t := fA i.succ
    have hSigNegForms :
        sigNeg ((((C - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin m → ℝ))) ≤
          sigNeg ((((A - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin (m + 1) → ℝ))) := by
      simpa [C] using (castSuccPrincipalCompressionShiftedSigBounds hA t).2
    have hSigNegSet :
        Set.ncard {j : Fin m | hC.eigenvalues j < t} ≤
          Set.ncard {j : Fin (m + 1) | hA.eigenvalues j < t} := by
      -- Rewrite the signature bounds into public threshold counts, then transport them to the
      -- ordered visible `Fin.cast` indexing.
      rw [hermitianShift_sigNeg_eq_card_lt (hM := hC) (t := t),
        hermitianShift_sigNeg_eq_card_lt (hM := hA) (t := t)] at hSigNegForms
      exact hSigNegForms
    have hSigNeg :
        (Finset.univ.filter fun j : Fin m => fC j < t).card ≤
          (Finset.univ.filter fun j : Fin (m + 1) => fA j < t).card := by
      rw [hermitianThresholdCount_eq_hiddenFilterCard (hM := hC) (R := fun x => x < t),
        hermitianThresholdCount_eq_hiddenFilterCard (hM := hA) (R := fun x => x < t)] at hSigNegSet
      simpa [fA, fC] using hSigNegSet
    have hACountGe :
        i.succ < (Finset.univ.filter fun j : Fin (m + 1) => t ≤ fA j).card := by
      -- The slot `i.succ` itself already belongs to the ambient non-strict threshold set.
      simpa [t, fA] using antitoneSelf_lt_geCount hAanti i.succ
    have hSplitA :
        (Finset.univ.filter fun j : Fin (m + 1) => t ≤ fA j).card +
            (Finset.univ.filter fun j : Fin (m + 1) => fA j < t).card =
          m + 1 := by
      -- Each ambient ordered slot is either at least `t` or strictly below `t`.
      simpa [Finset.card_univ, not_lt, t, add_comm, add_left_comm, add_assoc] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin (m + 1) => fA j < t))
    have hSplitC :
        (Finset.univ.filter fun j : Fin m => t ≤ fC j).card +
            (Finset.univ.filter fun j : Fin m => fC j < t).card =
          m := by
      -- The same threshold partition works on the compression as well.
      simpa [Finset.card_univ, not_lt, t, add_comm, add_left_comm, add_assoc] using
        (Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun j : Fin m => fC j < t))
    have hACountLt :
        (Finset.univ.filter fun j : Fin (m + 1) => fA j < t).card ≤ m - i.succ := by
      -- The ambient successor threshold leaves at most `m - (i + 1)` slots strictly below `t`.
      omega
    have hCCountLt :
        (Finset.univ.filter fun j : Fin m => fC j < t).card ≤ m - i.succ :=
      le_trans hSigNeg hACountLt
    have hCCountGe :
        i < (Finset.univ.filter fun j : Fin m => t ≤ fC j).card := by
      -- The compression cannot lose enough `≥ t` slots to push the `i`-th ordered entry below
      -- the ambient successor threshold.
      have hSuccLeM : (i : ℕ) + 1 ≤ m := by
        simpa using Nat.succ_le_of_lt i.isLt
      have hBudget :
          (Finset.univ.filter fun j : Fin m => fC j < t).card + ((i : ℕ) + 1) ≤ m := by
        calc
          (Finset.univ.filter fun j : Fin m => fC j < t).card + ((i : ℕ) + 1) ≤
              (m - i.succ) + ((i : ℕ) + 1) := by
                simpa [add_comm, add_left_comm, add_assoc] using
                  add_le_add_right hCCountLt ((i : ℕ) + 1)
          _ = m := by
            simpa using Nat.sub_add_cancel hSuccLeM
      have hSplitC' :
          (Finset.univ.filter fun j : Fin m => fC j < t).card +
              (Finset.univ.filter fun j : Fin m => t ≤ fC j).card =
            m := by
        simpa [add_comm] using hSplitC
      have hCCountGeNat :
          (i : ℕ) + 1 ≤ (Finset.univ.filter fun j : Fin m => t ≤ fC j).card := by
        have hBudget' :
            (Finset.univ.filter fun j : Fin m => fC j < t).card + ((i : ℕ) + 1) ≤
              (Finset.univ.filter fun j : Fin m => fC j < t).card +
                (Finset.univ.filter fun j : Fin m => t ≤ fC j).card := by
          rw [hSplitC']
          exact hBudget
        exact Nat.le_of_add_le_add_left hBudget'
      exact lt_of_lt_of_le (Nat.lt_succ_self (i : ℕ)) hCCountGeNat
    simpa [t, fC] using
      (Tuple.lt_card_ge_iff_apply_ge_of_antitone
        (f := fC) (a := t) (j := i) hCanti).1 hCCountGe
  · let t := fA (Fin.castSucc i)
    have hSigPosForms :
        sigPos ((((C - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin m → ℝ))) ≤
          sigPos ((((A - t • 1).toQuadraticForm') : QuadraticForm ℝ (Fin (m + 1) → ℝ))) := by
      simpa [C] using (castSuccPrincipalCompressionShiftedSigBounds hA t).1
    have hSigPosSet :
        Set.ncard {j : Fin m | t < hC.eigenvalues j} ≤
          Set.ncard {j : Fin (m + 1) | t < hA.eigenvalues j} := by
      -- Rewrite the signature bounds into public threshold counts, then transport them to the
      -- ordered visible `Fin.cast` indexing.
      rw [hermitianShift_sigPos_eq_card_gt (hM := hC) (t := t),
        hermitianShift_sigPos_eq_card_gt (hM := hA) (t := t)] at hSigPosForms
      exact hSigPosForms
    have hSigPos :
        (Finset.univ.filter fun j : Fin m => t < fC j).card ≤
          (Finset.univ.filter fun j : Fin (m + 1) => t < fA j).card := by
      rw [hermitianThresholdCount_eq_hiddenFilterCard (hM := hC) (R := fun x => t < x),
        hermitianThresholdCount_eq_hiddenFilterCard (hM := hA) (R := fun x => t < x)] at hSigPosSet
      simpa [fA, fC] using hSigPosSet
    have hACountAbove :
        (Finset.univ.filter fun j : Fin (m + 1) => t < fA j).card ≤ i := by
      -- At the predecessor slot, at most `i` ambient entries lie strictly above its value.
      simpa [t, fA] using antitoneStrictAboveCount_le hAanti (Fin.castSucc i)
    have hCCountAbove :
        (Finset.univ.filter fun j : Fin m => t < fC j).card ≤ i :=
      le_trans hSigPos hACountAbove
    apply not_lt.mp
    intro hgt
    have hTooManyAbove :
        i < (Finset.univ.filter fun j : Fin m => t < fC j).card := by
      -- If the compression's `i`-th ordered entry were above `t`, the tuple-count criterion
      -- would force too many compression entries above the threshold.
      exact
        (Tuple.lt_card_gt_iff_apply_gt_of_antitone
          (f := fC) (a := t) (j := i) hCanti).2 hgt
    exact (not_lt_of_ge hCCountAbove) hTooManyAbove

/-- Helper for Chapter05 Theorem 5.5.5: at `γ = 1`, the SSVM self-update is exactly the Broyden
convex-class update with the same `φ`. -/
lemma ssvmInverseUpdate_self_one_eq_broydenClassInverseUpdate
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin n)) {φ : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrSr : 0 < dotProduct r (S.mulVec r)) :
    ssvmInverseUpdate S r r φ 1 = broydenClassInverseUpdate S r r φ := by
  have hSsymm : S.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hS
  -- Rewrite both owners to the common source-facing explicit formula.
  rw [ssvmInverseUpdate_one_eq_broydenClassDirection S r r φ (le_of_lt hrSr)]
  rw [broydenClassInverseUpdate_eq_explicit S hSsymm r r φ hrr hrSr]

lemma dotProduct_self_pos_of_self_ne_zero {m : ℕ}
    {x : EuclideanSpace ℝ (Fin m)} (hx : dotProduct x x ≠ 0) :
    0 < dotProduct x x := by
  apply _root_.dotProduct_self_pos_of_ne_zero
  intro h
  exact hx (by rw [h, dotProduct_zero])

/-- Helper for Chapter05 Theorem 5.5.5: the self-DFP endpoint is already in the exact
positive-then-negative rank-one normal form used by the public Chapter01 wrappers. -/
lemma dfpSelfPositiveNegativeRankOneNormalForm
    {S : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) :
    dfpInverseUpdate S r r =
      (S + (dotProduct r r)⁻¹ • Matrix.vecMulVec r r) +
        (-(dotProduct r (S.mulVec r))⁻¹) • Matrix.vecMulVec (S.mulVec r) (S.mulVec r) := by
  -- Expand the DFP owner and rewrite the trailing subtraction as addition of a negative term.
  simp [dfpInverseUpdate, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Helper for Chapter05 Theorem 5.5.5: on the scaled owner, the self-DFP endpoint already gives
the lower shifted interlacing bound needed later for the SSVM update. -/
lemma dfpSelfShiftedLowerBound_scaledOwner
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : 0 < dotProduct r (S.mulVec r))
    (i : Fin m) :
    let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
    hS.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
      hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    S + (dotProduct r r)⁻¹ • Matrix.vecMulVec r r
  have hρpos : 0 < (dotProduct r r)⁻¹ := by
    -- Inverting a positive Euclidean norm-square keeps the first DFP coefficient positive.
    exact inv_pos.mpr (dotProduct_self_pos_of_self_ne_zero hrr)
  have hτneg : -(dotProduct r (S.mulVec r))⁻¹ < 0 := by
    -- The self-curvature denominator is positive, so the second DFP coefficient is negative.
    exact neg_neg_iff_pos.mpr (inv_pos.mpr hrSr)
  have hA : A.IsHermitian := by
    -- The first DFP step is a positive rank-one update of the Hermitian owner `S`.
    simpa [A] using hS.add_smul_vecMulVec_self (dotProduct r r)⁻¹ r
  have hBase :
      hS.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hA.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    -- Same-index positive interlacing upgrades `S_(i+1)` to the same slot of the intermediate
    -- positive update.
    simpa [A] using eigenvalues_le_rankOneUpdate_eigenvalues_of_pos hS r hρpos i.succ
  have hStep :
      hA.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        (hA.add_smul_vecMulVec_self
          (-(dotProduct r (S.mulVec r))⁻¹) (Matrix.toEuclideanLin S r)).eigenvalues₀
          (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- The final negative rank-one correction shifts the ordered list one slot to the left.
    simpa using
      eigenvalues_succ_le_rankOneUpdate_eigenvalues_of_neg
        hA (Matrix.toEuclideanLin S r) hτneg i
  let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
  -- Rewrite the intermediate owner back to the canonical DFP endpoint and compose the two bounds.
  simpa [A, hD, dfpSelfPositiveNegativeRankOneNormalForm, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply] using
    le_trans hBase hStep

/-- Helper for Chapter05 Theorem 5.5.5: on the scaled owner, each ordered eigenvalue of the
intermediate SSVM point lies between the corresponding DFP and BFGS endpoint eigenvalues. -/
lemma ssvmSelfEigenvalueSandwich_scaledOwner
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1))) {φ : ℝ}
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hrSr : 0 < dotProduct r (S.mulVec r))
    (i : Fin (m + 1)) :
    let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
    let hM : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hS r φ 1
    let hB : (bfgsInverseUpdate S r r).IsHermitian :=
      bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
    hD.eigenvalues₀ (Fin.cast (by simp) i) ≤ hM.eigenvalues₀ (Fin.cast (by simp) i) ∧
      hM.eigenvalues₀ (Fin.cast (by simp) i) ≤ hB.eigenvalues₀ (Fin.cast (by simp) i) := by
  let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
  let hM : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
  constructor
  · by_cases hφ0 : φ = 0
    · -- At the lower endpoint, the SSVM update is exactly the DFP self-update.
      subst hφ0
      simpa [hD, hM, ssvmInverseUpdate_eq_dfpInverseUpdate_add]
    · have hφpos : 0 < φ := by
        refine lt_of_le_of_ne hφ.1 ?_
        simpa [eq_comm] using hφ0
      have hσ : 0 < φ * dotProduct r (S.mulVec r) := mul_pos hφpos hrSr
      have hEq :
          ssvmInverseUpdate S r r φ 1 =
            dfpInverseUpdate S r r +
              (φ * dotProduct r (S.mulVec r)) •
                Matrix.vecMulVec (ssvmCorrectionVector S r r) (ssvmCorrectionVector S r r) := by
        -- Rewrite the affine SSVM segment in the rank-one normal form expected by
        -- `eigenvalues_le_rankOneUpdate_eigenvalues_of_pos`.
        rw [ssvmInverseUpdate_eq_dfpInverseUpdate_add]
        simp [smul_smul]
      -- Apply same-index positive interlacing from the DFP endpoint to the interior SSVM point.
      simpa [hD, hM, hEq] using
        (eigenvalues_le_rankOneUpdate_eigenvalues_of_pos
          hD (ssvmCorrectionVector S r r) hσ i)
  · by_cases hφ1 : φ = 1
    · -- At the upper endpoint, the SSVM update is exactly the BFGS self-update.
      subst hφ1
      simpa [hM, hB, ssvmInverseUpdate_self_one_eq_bfgsInverseUpdate hS r hrSr.ne']
    · have hOneMinusPos : 0 < 1 - φ := sub_pos.mpr (lt_of_le_of_ne hφ.2 hφ1)
      have hσ : 0 < (1 - φ) * dotProduct r (S.mulVec r) := mul_pos hOneMinusPos hrSr
      have hEq :
          bfgsInverseUpdate S r r =
            ssvmInverseUpdate S r r φ 1 +
              ((1 - φ) * dotProduct r (S.mulVec r)) •
                Matrix.vecMulVec (ssvmCorrectionVector S r r) (ssvmCorrectionVector S r r) := by
        -- Rewrite the BFGS endpoint to the same rank-one segment normal form as the interior
        -- SSVM point.
        rw [← ssvmInverseUpdate_self_one_eq_bfgsInverseUpdate hS r hrSr.ne']
        rw [ssvmInverseUpdate_eq_dfpInverseUpdate_add, ssvmInverseUpdate_eq_dfpInverseUpdate_add]
        ext a b
        simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
        ring
      -- Apply same-index positive interlacing from the interior SSVM point to the BFGS endpoint.
      simpa [hM, hB, hEq] using
        (eigenvalues_le_rankOneUpdate_eigenvalues_of_pos
          hM (ssvmCorrectionVector S r r) hσ i)

/-- Helper for Chapter05 Theorem 5.5.5: a nonzero secant direction can be placed at the last
coordinate of an orthonormal basis of `EuclideanSpace ℝ (Fin (m + 1))`. -/
lemma exists_orthonormalBasis_last_eq_normalized
    {m : ℕ} {r : EuclideanSpace ℝ (Fin (m + 1))} (hr : r ≠ 0) :
    ∃ b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1))),
      b (Fin.last m) = ‖r‖⁻¹ • r := by
  let u : EuclideanSpace ℝ (Fin (m + 1)) := ‖r‖⁻¹ • r
  have hrnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have huNorm : ‖u‖ = 1 := by
    -- Normalize the secant direction once so the singleton family is already orthonormal.
    dsimp [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ hrnorm
  have hSingleton :
      Orthonormal ℝ (({Fin.last m} : Set (Fin (m + 1))).restrict (fun _ ↦ u)) := by
    -- A singleton family is orthonormal exactly when its unique vector has norm `1`.
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim _ _
    subst hij
    simp [huNorm]
  obtain ⟨b, hb⟩ :=
    Orthonormal.exists_orthonormalBasis_extension_of_card_eq (by simp) hSingleton
  -- Read back the extension clause at the distinguished last coordinate.
  refine ⟨b, ?_⟩
  simpa [u] using hb (Fin.last m) (by simp)

/-- Helper for Chapter05 Theorem 5.5.5: on vectors orthogonal to `r`, the self-BFGS quadratic
form agrees exactly with the quadratic form of the Hermitian owner `S`. -/
lemma bfgsSelfQuadratic_eq_of_orthogonal
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {r x : EuclideanSpace ℝ (Fin n)}
    (hrr : dotProduct r r ≠ 0) (hx : dotProduct r x = 0) :
    dotProduct x ((bfgsInverseUpdate S r r).mulVec x) = dotProduct x (S.mulVec x) := by
  -- Route correction: specialize the projected-quadratic formula to the orthogonal complement of
  -- `r`, where the projection residual is just the original vector.
  simpa [hx] using bfgsSelfQuadratic_eq_projectedQuadratic hS r x hrr

/-- Helper for Chapter05 Theorem 5.5.5: the self-BFGS update fixes the secant direction itself. -/
lemma bfgsInverseUpdate_self_mulVec_eq_self
    {S : Matrix (Fin n) (Fin n) ℝ} (r : EuclideanSpace ℝ (Fin n)) (hrr : dotProduct r r ≠ 0) :
    (bfgsInverseUpdate S r r).mulVec r = r := by
  -- Specialize the inverse-form secant equation to the self-update `s = y = r`.
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
    congrArg WithLp.ofLp (bfgsInverseUpdate_mulVec S r r hrr)

/-- Helper for Chapter05 Theorem 5.5.5: on the orthogonal complement of `r`, the self-BFGS
bilinear form agrees with the Hermitian owner `S`. -/
lemma bfgsSelfBilinear_eq_of_orthogonal
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsHermitian) {r x y : EuclideanSpace ℝ (Fin n)}
    (hrr : dotProduct r r ≠ 0)
    (hx : dotProduct r x = 0) (hy : dotProduct r y = 0) :
    dotProduct x ((bfgsInverseUpdate S r r).mulVec y) = dotProduct x (S.mulVec y) := by
  let B : Matrix (Fin n) (Fin n) ℝ := bfgsInverseUpdate S r r
  have hSsymm : S.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hS
  have hBsymm : B.IsSymm := by
    -- The self-BFGS endpoint stays symmetric without any additional curvature side conditions.
    simpa [B, broydenClassInverseUpdate_one] using
      broydenClassInverseUpdate_isSymm hSsymm r r (1 : ℝ)
  have hxx :
      dotProduct x (B.mulVec x) = dotProduct x (S.mulVec x) := by
    -- First record the quadratic-form equality on the first orthogonal vector.
    simpa [B] using bfgsSelfQuadratic_eq_of_orthogonal hS hrr hx
  have hyy :
      dotProduct y (B.mulVec y) = dotProduct y (S.mulVec y) := by
    -- The same quadratic-form equality holds on the second orthogonal vector.
    simpa [B] using bfgsSelfQuadratic_eq_of_orthogonal hS hrr hy
  have hxyOrth : dotProduct r (x + y) = 0 := by
    -- Orthogonality to `r` is closed under vector addition.
    simpa [dotProduct_add, hx, hy]
  have hxyDiag :
      dotProduct (x + y) (B.mulVec (x + y)) =
        dotProduct (x + y) (S.mulVec (x + y)) := by
    -- Apply the quadratic-form identity once more to `x + y`.
    simpa [B] using bfgsSelfQuadratic_eq_of_orthogonal hS hrr hxyOrth
  have hBxy :
      dotProduct y (B.mulVec x) = dotProduct x (B.mulVec y) := by
    -- Symmetry lets us swap the BFGS action between the two arguments.
    simpa [B, hBsymm.eq, dotProduct_comm] using Matrix.dotProduct_transpose_mulVec B y x
  have hSxy :
      dotProduct y (S.mulVec x) = dotProduct x (S.mulVec y) := by
    -- The same swap is valid for the Hermitian owner `S`.
    simpa [hSsymm.eq, dotProduct_comm] using Matrix.dotProduct_transpose_mulVec S y x
  have hExpanded :
      dotProduct x (B.mulVec x) + 2 * dotProduct x (B.mulVec y) + dotProduct y (B.mulVec y) =
        dotProduct x (S.mulVec x) + 2 * dotProduct x (S.mulVec y) + dotProduct y (S.mulVec y) := by
    -- Expand the two quadratic forms on `x + y` and identify the mixed terms by symmetry.
    have hBx :
        dotProduct (x + y) (B.mulVec x) =
          dotProduct x (B.mulVec x) + dotProduct y (B.mulVec x) := by
      simpa using add_dotProduct x y (B.mulVec x)
    have hBy :
        dotProduct (x + y) (B.mulVec y) =
          dotProduct x (B.mulVec y) + dotProduct y (B.mulVec y) := by
      simpa using add_dotProduct x y (B.mulVec y)
    have hSx :
        dotProduct (x + y) (S.mulVec x) =
          dotProduct x (S.mulVec x) + dotProduct y (S.mulVec x) := by
      simpa using add_dotProduct x y (S.mulVec x)
    have hSy :
        dotProduct (x + y) (S.mulVec y) =
          dotProduct x (S.mulVec y) + dotProduct y (S.mulVec y) := by
      simpa using add_dotProduct x y (S.mulVec y)
    calc
      dotProduct x (B.mulVec x) + 2 * dotProduct x (B.mulVec y) + dotProduct y (B.mulVec y)
          = dotProduct (x + y) (B.mulVec (x + y)) := by
              rw [Matrix.mulVec_add, dotProduct_add, hBx, hBy, hBxy]
              ring
      _ = dotProduct (x + y) (S.mulVec (x + y)) := hxyDiag
      _ = dotProduct x (S.mulVec x) + 2 * dotProduct x (S.mulVec y) + dotProduct y (S.mulVec y) := by
            rw [Matrix.mulVec_add, dotProduct_add, hSx, hSy, hSxy]
            ring
  -- Subtract the two diagonal identities from the `x + y` identity to isolate the mixed term.
  nlinarith [hxx, hyy, hExpanded]

/-- Helper for Chapter05 Theorem 5.5.5: in an orthonormal basis whose last vector is parallel to
`r`, every earlier basis vector is orthogonal to `r`. -/
private lemma adaptedBasis_dotProduct_eq_zero
    {m : ℕ} {r : EuclideanSpace ℝ (Fin (m + 1))}
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i : Fin m) :
    dotProduct r (b (Fin.castSucc i)) = 0 := by
  have hLastOrth :
      dotProduct (b (Fin.last m)) (b (Fin.castSucc i)) = 0 := by
    -- Distinct vectors in the adapted orthonormal basis are orthogonal.
    have hRaw :
        inner ℝ (b (Fin.castSucc i)) (b (Fin.last m)) =
          if Fin.castSucc i = Fin.last m then 1 else 0 := by
      simpa using (orthonormal_iff_ite.mp b.orthonormal (Fin.castSucc i) (Fin.last m))
    have hInner : inner ℝ (b (Fin.castSucc i)) (b (Fin.last m)) = 0 := by
      simpa [Fin.castSucc_ne_last i] using hRaw
    show inner ℝ (b (Fin.castSucc i)) (b (Fin.last m)) = 0
    exact hInner
  have hr_ne : r ≠ 0 := by
    -- A nonzero self-dot-product forces the secant direction itself to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  have hrnorm : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr_ne
  have hScaled : dotProduct (‖r‖⁻¹ • r) (b (Fin.castSucc i)) = 0 := by
    simpa [hbLast] using hLastOrth
  have hScaled' : ‖r‖⁻¹ * dotProduct r (b (Fin.castSucc i)) = 0 := by
    simpa [dotProduct_smul] using hScaled
  exact (mul_eq_zero.mp hScaled').resolve_left (inv_ne_zero hrnorm)

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the self-BFGS endpoint
still fixes the distinguished last basis vector. -/
private lemma adaptedBasis_bfgsSelf_last_mulVec_eq
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) :
    (bfgsInverseUpdate S r r).mulVec (b (Fin.last m)) = b (Fin.last m) := by
  have hFix : (bfgsInverseUpdate S r r).mulVec r = r :=
    bfgsInverseUpdate_self_mulVec_eq_self r hrr
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := bfgsInverseUpdate S r r
  have hFix' : B *ᵥ r.ofLp = r.ofLp := by
    simpa [B] using hFix
  have hSmul :
      B *ᵥ (‖r‖⁻¹ • r.ofLp) = ‖r‖⁻¹ • (B *ᵥ r.ofLp) := by
    ext a
    simp [Matrix.mulVec, Finset.smul_sum]
  -- Rewrite the last basis vector through the normalized secant direction and use the exact
  -- self-BFGS secant equation on `r`.
  calc
    B *ᵥ (b (Fin.last m)).ofLp = B *ᵥ (‖r‖⁻¹ • r.ofLp) := by
      rw [hbLast, WithLp.ofLp_smul]
    _ = ‖r‖⁻¹ • (B *ᵥ r.ofLp) := hSmul
    _ = ‖r‖⁻¹ • r.ofLp := by rw [hFix']
    _ = (b (Fin.last m)).ofLp := by
      rw [hbLast, WithLp.ofLp_smul]

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the last column of the
self-BFGS endpoint has no visible entries above the distinguished last slot. -/
private lemma adaptedBasis_bfgsSelf_lastColumn_dot_eq_zero
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i : Fin m) :
    dotProduct (b (Fin.castSucc i)) ((bfgsInverseUpdate S r r).mulVec (b (Fin.last m))) = 0 := by
  -- The last basis vector is fixed by the self-BFGS endpoint, so the claimed entry reduces to the
  -- orthogonality of distinct basis vectors.
  rw [adaptedBasis_bfgsSelf_last_mulVec_eq r hrr hbLast]
  have hRaw :
      inner ℝ (b (Fin.last m)) (b (Fin.castSucc i)) =
        if Fin.last m = Fin.castSucc i then 1 else 0 := by
    simpa using (orthonormal_iff_ite.mp b.orthonormal (Fin.last m) (Fin.castSucc i))
  have hInner : inner ℝ (b (Fin.last m)) (b (Fin.castSucc i)) = 0 := by
    have hneq : Fin.last m ≠ Fin.castSucc i := by
      simpa [eq_comm] using Fin.castSucc_ne_last i
    simpa [hneq] using hRaw
  show inner ℝ (b (Fin.last m)) (b (Fin.castSucc i)) = 0
  exact hInner

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the last row of the
self-BFGS endpoint has no visible entries before the distinguished last slot. -/
private lemma adaptedBasis_bfgsSelf_lastRow_dot_eq_zero
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i : Fin m) :
    dotProduct (b (Fin.last m)) ((bfgsInverseUpdate S r r).mulVec (b (Fin.castSucc i))) = 0 := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := bfgsInverseUpdate S r r
  have hB : B.IsHermitian := bfgsInverseUpdate_self_isHermitian hS r hrSr
  have hBsymm : B.IsSymm := by
    -- The self-BFGS endpoint is symmetric over `ℝ`, so its quadratic form can be swapped.
    simpa [B, Matrix.isHermitian_iff_isSymm] using hB
  have hSwap :
      dotProduct (b (Fin.last m)) (B.mulVec (b (Fin.castSucc i))) =
        dotProduct (b (Fin.castSucc i)) (B.mulVec (b (Fin.last m))) := by
    -- Swap the BFGS action across the Euclidean pairing using symmetry of the endpoint.
    simpa [B, hBsymm.eq, dotProduct_comm] using
      Matrix.dotProduct_transpose_mulVec B (b (Fin.last m)) (b (Fin.castSucc i))
  rw [hSwap]
  exact adaptedBasis_bfgsSelf_lastColumn_dot_eq_zero r hrr hbLast i

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the top-left visible
block of the self-BFGS endpoint agrees with the same visible block of the Hermitian owner `S`. -/
private lemma adaptedBasis_bfgsSelf_topLeft_bilinear_eq
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i j : Fin m) :
    dotProduct (b (Fin.castSucc i)) ((bfgsInverseUpdate S r r).mulVec (b (Fin.castSucc j))) =
      dotProduct (b (Fin.castSucc i)) (S.mulVec (b (Fin.castSucc j))) := by
  have hiOrth : dotProduct r (b (Fin.castSucc i)) = 0 :=
    adaptedBasis_dotProduct_eq_zero hrr hbLast i
  have hjOrth : dotProduct r (b (Fin.castSucc j)) = 0 :=
    adaptedBasis_dotProduct_eq_zero hrr hbLast j
  -- On the orthogonal complement of `r`, the self-BFGS bilinear form agrees exactly with the
  -- original Hermitian owner.
  simpa using
    bfgsSelfBilinear_eq_of_orthogonal hS hrr hiOrth hjOrth

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the distinguished last
diagonal entry of the self-BFGS endpoint is exactly `1`. -/
private lemma adaptedBasis_bfgsSelf_lastDiagonal_eq_one
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) :
    dotProduct (b (Fin.last m)) ((bfgsInverseUpdate S r r).mulVec (b (Fin.last m))) = 1 := by
  -- The self-BFGS endpoint fixes the last basis vector, and that basis vector has unit norm.
  rw [adaptedBasis_bfgsSelf_last_mulVec_eq r hrr hbLast]
  have hRaw :
      inner ℝ (b (Fin.last m)) (b (Fin.last m)) =
        if Fin.last m = Fin.last m then 1 else 0 := by
    simpa using (orthonormal_iff_ite.mp b.orthonormal (Fin.last m) (Fin.last m))
  have hInner : inner ℝ (b (Fin.last m)) (b (Fin.last m)) = 1 := by
    simpa using hRaw
  show inner ℝ (b (Fin.last m)) (b (Fin.last m)) = 1
  exact hInner

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the last column of the
matrix representation of the self-BFGS endpoint has no visible entries above the distinguished
last slot. -/
private lemma adaptedBasis_bfgsSelf_toMatrix_lastColumn_eq_zero
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i : Fin m) :
    LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
        (Fin.castSucc i) (Fin.last m) = 0 := by
  -- Rewrite the matrix entry into the corresponding basis-vector bilinear pairing.
  simpa [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm] using
    adaptedBasis_bfgsSelf_lastColumn_dot_eq_zero r hrr hbLast i

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the last row of the
matrix representation of the self-BFGS endpoint has no visible entries before the distinguished
last slot. -/
private lemma adaptedBasis_bfgsSelf_toMatrix_lastRow_eq_zero
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i : Fin m) :
    LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
        (Fin.last m) (Fin.castSucc i) = 0 := by
  -- Rewrite the matrix entry into the corresponding basis-vector bilinear pairing.
  simpa [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm] using
    adaptedBasis_bfgsSelf_lastRow_dot_eq_zero hS r hrr hrSr hbLast i

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the top-left visible
block of the matrix representation of the self-BFGS endpoint agrees with the corresponding visible
block of the Hermitian owner. -/
private lemma adaptedBasis_bfgsSelf_toMatrix_topLeft_eq
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) (i j : Fin m) :
    LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
        (Fin.castSucc i) (Fin.castSucc j) =
      LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
        (Fin.castSucc i) (Fin.castSucc j) := by
  -- Rewrite both matrix entries into basis-vector bilinear pairings on the adapted basis.
  simpa [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm] using
    adaptedBasis_bfgsSelf_topLeft_bilinear_eq hS r hrr hbLast i j

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the distinguished last
diagonal entry of the self-BFGS matrix representation is `1`. -/
private lemma adaptedBasis_bfgsSelf_toMatrix_lastDiagonal_eq_one
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) :
    LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
        (Fin.last m) (Fin.last m) = 1 := by
  -- Rewrite the matrix entry into the corresponding basis-vector quadratic pairing.
  simpa [LinearMap.toMatrix_apply, OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    star_trivial, dotProduct_comm] using
    adaptedBasis_bfgsSelf_lastDiagonal_eq_one r hrr hbLast

/-- Helper for Chapter05 Theorem 5.5.5: in an adapted orthonormal basis, the self-BFGS endpoint
has the expected block form, with visible top-left block equal to the owner's visible compression,
zero off-diagonal entries in the last row and column, and last diagonal entry `1`. -/
private lemma adaptedBasis_bfgsSelf_toMatrix_blockSpec
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) :
    let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
    let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
    MB.submatrix Fin.castSucc Fin.castSucc = MS.submatrix Fin.castSucc Fin.castSucc ∧
      (∀ i : Fin m, MB (Fin.castSucc i) (Fin.last m) = 0) ∧
      (∀ i : Fin m, MB (Fin.last m) (Fin.castSucc i) = 0) ∧
      MB (Fin.last m) (Fin.last m) = 1 := by
  let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Match the visible top-left block entrywise against the owner's basis matrix.
    ext i j
    simpa [MB, MS, Matrix.submatrix_apply] using
      adaptedBasis_bfgsSelf_toMatrix_topLeft_eq hS r hrr hbLast i j
  · intro i
    -- The adapted-basis last column is already zero above the distinguished last slot.
    simpa [MB] using adaptedBasis_bfgsSelf_toMatrix_lastColumn_eq_zero r hrr hbLast i
  · intro i
    -- The adapted-basis last row is already zero before the distinguished last slot.
    simpa [MB] using adaptedBasis_bfgsSelf_toMatrix_lastRow_eq_zero hS r hrr hrSr hbLast i
  · -- The distinguished last diagonal entry is the exact secant eigenvalue `1`.
    simpa [MB] using adaptedBasis_bfgsSelf_toMatrix_lastDiagonal_eq_one r hrr hbLast

/-- Helper for Chapter05 Theorem 5.5.5: on `Fin (m + 1)`, the two standard embeddings of
`Fin m` into the initial segment of `Fin (m + 1)` coincide. -/
private lemma castAdd_one_eq_castSucc
    {m : ℕ} (i : Fin m) :
    Fin.castAdd 1 i = Fin.castSucc i := by
  -- Both embeddings keep the same underlying natural number.
  rfl

/-- Helper for Chapter05 Theorem 5.5.5: `Fin 1` has a unique index. -/
private lemma finOne_eq_zero (i : Fin 1) : i = 0 := by
  apply Fin.ext
  omega

/-- Helper for Chapter05 Theorem 5.5.5: the unique right-block index in `finSumFinEquiv`
lands on the last coordinate. -/
private lemma natAdd_zero_eq_last {m : ℕ} :
    Fin.natAdd m (0 : Fin 1) = Fin.last m := by
  -- The last coordinate of `Fin (m + 1)` is exactly the transported natural number `m`.
  apply Fin.ext
  simp [Fin.natAdd, Fin.last]

/-- Helper for Chapter05 Theorem 5.5.5: the right summand of `finSumFinEquiv` is the last
coordinate of `Fin (m + 1)`. -/
private lemma finSumFinEquiv_apply_right_last
    {m : ℕ} (j : Fin 1) :
    finSumFinEquiv (Sum.inr j : Fin m ⊕ Fin 1) = Fin.last m := by
  -- The unique `Fin 1` index is sent to the distinguished last coordinate.
  cases finOne_eq_zero j
  simpa [natAdd_zero_eq_last] using finSumFinEquiv_apply_right (0 : Fin 1)

/-- Helper for Chapter05 Theorem 5.5.5: reindexing the adapted-basis self-BFGS matrix by
`finSumFinEquiv.symm` exposes the visible compression block and the distinguished eigenvalue `1`
as an explicit block-diagonal matrix. -/
private lemma adaptedBasis_bfgsSelf_toMatrix_reindex_eq_fromBlocks
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) :
    let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
    let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
    let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
    Matrix.reindex e.symm e.symm MB =
      Matrix.fromBlocks (MS.submatrix Fin.castSucc Fin.castSucc) 0 0
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  rcases adaptedBasis_bfgsSelf_toMatrix_blockSpec hS r hrr hrSr hbLast with
    ⟨hTopLeft, hLastCol, hLastRow, hLastDiag⟩
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · -- The visible top-left block is exactly the compression of the owner in the adapted basis.
    have hEntry :=
      congrArg (fun M ↦ M i j) hTopLeft
    simpa [e, castAdd_one_eq_castSucc, MB, MS, Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.submatrix_apply] using hEntry
  · -- The last column above the distinguished slot is zero.
    cases finOne_eq_zero j
    simpa [e, castAdd_one_eq_castSucc, natAdd_zero_eq_last, finSumFinEquiv_apply_right_last, MB,
      Matrix.reindex_apply, Matrix.fromBlocks_apply₁₂] using hLastCol i
  · -- The last row before the distinguished slot is zero.
    cases finOne_eq_zero i
    simpa [e, castAdd_one_eq_castSucc, natAdd_zero_eq_last, finSumFinEquiv_apply_right_last, MB,
      Matrix.reindex_apply, Matrix.fromBlocks_apply₂₁] using hLastRow j
  · -- The last diagonal entry is the explicit eigenvalue `1`.
    cases finOne_eq_zero i
    cases finOne_eq_zero j
    simpa [e, natAdd_zero_eq_last, finSumFinEquiv_apply_right_last, MB, Matrix.reindex_apply,
      Matrix.fromBlocks_apply₂₂] using hLastDiag

/-- Helper for Chapter05 Theorem 5.5.5: the adapted-basis self-BFGS matrix has characteristic
polynomial `(X - 1)` times the characteristic polynomial of the visible compression block. -/
private lemma adaptedBasis_bfgsSelf_charpolyFactor
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : dotProduct r (S.mulVec r) ≠ 0)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (hbLast : b (Fin.last m) = ‖r‖⁻¹ • r) :
    let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
    let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
    MB.charpoly = (Polynomial.X - 1) * (MS.submatrix Fin.castSucc Fin.castSucc).charpoly := by
  let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  let e : Fin m ⊕ Fin 1 ≃ Fin (m + 1) := finSumFinEquiv
  have hBlock :
      Matrix.reindex e.symm e.symm MB =
        Matrix.fromBlocks (MS.submatrix Fin.castSucc Fin.castSucc) 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    -- First expose the adapted-basis block matrix with its visible compression and terminal `1`.
    simpa [MB, MS, e] using
      adaptedBasis_bfgsSelf_toMatrix_reindex_eq_fromBlocks hS r hrr hrSr hbLast
  calc
    MB.charpoly = (Matrix.reindex e.symm e.symm MB).charpoly := by
      -- Characteristic polynomials are invariant under reindexing by an equivalence.
      symm
      rw [Matrix.charpoly_reindex]
    _ = (Matrix.fromBlocks (MS.submatrix Fin.castSucc Fin.castSucc) 0 0
          (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly := by
        rw [hBlock]
    _ = (MS.submatrix Fin.castSucc Fin.castSucc).charpoly *
          (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly := by
        -- The reindexed adapted-basis matrix is block diagonal, so its characteristic polynomial
        -- factors over the visible compression block and the terminal `1 × 1` block.
        simpa using
          Matrix.charpoly_fromBlocks_zero₂₁
            (MS.submatrix Fin.castSucc Fin.castSucc) (0 : Matrix (Fin m) (Fin 1) ℝ)
            (1 : Matrix (Fin 1) (Fin 1) ℝ)
    _ = (Polynomial.X - 1) * (MS.submatrix Fin.castSucc Fin.castSucc).charpoly := by
        -- The final `1 × 1` block contributes exactly the factor `(X - 1)`.
        rw [Matrix.charpoly_one, Fintype.card_fin, pow_one, mul_comm]

/-- Helper for Chapter05 Theorem 5.5.5: the reindexed block model `fromBlocks C 0 0 1` has
characteristic polynomial `(X - 1)` times the characteristic polynomial of `C`. -/
private lemma fromBlocksCompressionOneReindex_charpolyFactor
    {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    B.charpoly = (Polynomial.X - 1) * C.charpoly := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  calc
    B.charpoly =
        (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly := by
      change
        (Matrix.reindex finSumFinEquiv finSumFinEquiv
            (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))).charpoly =
          (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly
      simpa using
        (Matrix.charpoly_reindex finSumFinEquiv
          (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))
    _ = C.charpoly * (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly := by
      simpa using
        Matrix.charpoly_fromBlocks_zero₂₁
          C (0 : Matrix (Fin m) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
    _ = (Polynomial.X - 1) * C.charpoly := by
      rw [Matrix.charpoly_one, Fintype.card_fin, pow_one, mul_comm]

/-- Helper for Chapter05 Theorem 5.5.5: reindexing the canonical block model
`fromBlocks C 0 0 1` to `Fin (m + 1)` preserves Hermitian symmetry. -/
private lemma fromBlocksCompressionOneReindex_isHermitian
    {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsHermitian) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    B.IsHermitian := by
  -- First observe that the unreindexed block model is Hermitian, then transport that symmetry
  -- across `finSumFinEquiv`.
  have hBlock :
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHermitian := by
    simpa using Matrix.IsHermitian.fromBlocks hC (by simp) (Matrix.isHermitian_one)
  simpa using hBlock.reindex finSumFinEquiv

/-- Helper for Chapter05 Theorem 5.5.5: the reindexed block model
`fromBlocks C 0 0 1` has the distinguished ordered eigenvalue `1`. -/
private lemma fromBlocksCompressionOneReindex_existsEigenvalueOneIndex
    {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsHermitian) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let hB : B.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
    ∃ t : Fin (Fintype.card (Fin (m + 1))), hB.eigenvalues₀ t = 1 := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hB : B.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
  have hChar :
      B.charpoly = (Polynomial.X - 1) * C.charpoly := by
    simpa [B] using fromBlocksCompressionOneReindex_charpolyFactor (C := C)
  have hOneSpec : (1 : ℝ) ∈ spectrum ℝ B := by
    -- The characteristic polynomial factor `(X - 1)` forces `1` into the spectrum.
    exact Matrix.mem_spectrum_of_isRoot_charpoly <| by
      rw [hChar]
      simp
  have hOneRange : (1 : ℝ) ∈ Set.range hB.eigenvalues := by
    -- Hermitian matrices enumerate their real spectrum by the ordered eigenvalue list.
    simpa [hB.spectrum_real_eq_range_eigenvalues] using hOneSpec
  rcases hOneRange with ⟨t, ht⟩
  refine ⟨(Fintype.equivOfCardEq (Fintype.card_fin _)).symm t, ?_⟩
  change hB.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm t) = 1
  simpa [Matrix.IsHermitian.eigenvalues] using ht

/-- Helper for Chapter05 Theorem 5.5.5: the visible block `C` is the
`Fin.castSucc` principal compression of the reindexed block model, so the standard ordered
compression interlacing theorem applies directly. -/
private lemma fromBlocksCompressionOneReindex_orderedInterlacing
    {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsHermitian) (i : Fin m) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let hB : B.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
    hB.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hC.eigenvalues₀ (Fin.cast (by simp) i) ∧
      hC.eigenvalues₀ (Fin.cast (by simp) i) ≤
        hB.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hB : B.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
  have hCompression : B.submatrix Fin.castSucc Fin.castSucc = C := by
    -- The visible block of the reindexed block model is exactly the original matrix `C`.
    ext a b
    simp [B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁,
      castAdd_one_eq_castSucc]
  have hCompressedHermitian : C.IsHermitian := by
    -- After identifying the visible compression with `C`, the Hermitian witnesses coincide.
    simpa [hCompression] using castSuccPrincipalCompression_isHermitian hB
  have hHermitianEq : hCompressedHermitian = hC := by
    apply Subsingleton.elim
  -- Route correction: once the compression is identified explicitly, the block-model lemma is
  -- just the generic codimension-one interlacing theorem specialized to `B`.
  have hLeft :
      hB.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hCompressedHermitian.eigenvalues₀ (Fin.cast (by simp) i) := by
    simpa [hCompression, hermitianEigenvalues0_proofIrrel] using
      (castSuccPrincipalCompressionOrderedInterlacing (A := B) hB i).1
  have hRight :
      hCompressedHermitian.eigenvalues₀ (Fin.cast (by simp) i) ≤
        hB.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    simpa [hCompression, hermitianEigenvalues0_proofIrrel] using
      (castSuccPrincipalCompressionOrderedInterlacing (A := B) hB i).2
  constructor
  · simpa [B, hB, hHermitianEq] using hLeft
  · simpa [B, hB, hHermitianEq] using hRight

/-- Helper for Chapter05 Theorem 5.5.5: Hermitian matrices with the same characteristic
polynomial have the same visible strict-above-threshold counts. -/
private lemma hermitianStrictAboveVisibleCount_eq_of_charpolyEq
    {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hChar : A.charpoly = B.charpoly) (t : ℝ) :
    (Finset.univ.filter fun j : Fin k => t < hA.eigenvalues j).card =
      (Finset.univ.filter fun j : Fin k => t < hB.eigenvalues j).card := by
  calc
    (Finset.univ.filter fun j : Fin k => t < hA.eigenvalues j).card =
        Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots A.charpoly) := by
      rw [hA.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
      rfl
    _ = Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots B.charpoly) := by
      simp [hChar]
    _ = (Finset.univ.filter fun j : Fin k => t < hB.eigenvalues j).card := by
      rw [hB.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
      rfl

/-- Helper for Chapter05 Theorem 5.5.5: once the threshold is at least `1`, the appended
eigenvalue `1` in the explicit block model contributes nothing to the strict-above count. -/
private lemma fromBlocksCompressionOneReindex_strictAboveCount_eq_of_oneLe
    {m : ℕ} {C : Matrix (Fin m) (Fin m) ℝ} (hC : C.IsHermitian) {t : ℝ} (ht : 1 ≤ t) :
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      Matrix.reindex finSumFinEquiv finSumFinEquiv
        (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
    let hB : B.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
    (Finset.univ.filter fun j : Fin (m + 1) => t < hB.eigenvalues j).card =
      (Finset.univ.filter fun j : Fin m => t < hC.eigenvalues j).card := by
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hB : B.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
  have hChar :
      B.charpoly = (Polynomial.X - 1) * C.charpoly := by
    simpa [B] using fromBlocksCompressionOneReindex_charpolyFactor (C := C)
  calc
    (Finset.univ.filter fun j : Fin (m + 1) => t < hB.eigenvalues j).card =
        Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots B.charpoly) := by
      rw [hB.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
      rfl
    _ = Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots ((Polynomial.X - 1) * C.charpoly)) := by
      rw [hChar]
    _ =
        Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots (Polynomial.X - 1)) +
          Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots C.charpoly) := by
      rw [Polynomial.roots_mul]
      · exact Multiset.countP_add (p := fun x : ℝ => t < x) _ _
      · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero (1 : ℝ)) C.charpoly_monic.ne_zero
    _ = 0 + Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots C.charpoly) := by
      have hRootsOne : Polynomial.roots (Polynomial.X - 1 : Polynomial ℝ) = ({1} : Multiset ℝ) := by
        simpa using (Polynomial.roots_X_sub_C (1 : ℝ))
      rw [hRootsOne]
      have hNot : ¬ t < (1 : ℝ) := not_lt.mpr ht
      have hCountOne : Multiset.countP (fun x : ℝ => t < x) ({1} : Multiset ℝ) = 0 := by
        simpa [hNot, Multiset.countP_zero] using
          (Multiset.countP_cons_of_neg (p := fun x : ℝ => t < x) (a := 1) (s := (0 : Multiset ℝ)) hNot)
      simpa [hCountOne]
    _ = Multiset.countP (fun x : ℝ => t < x) (Polynomial.roots C.charpoly) := by simp
    _ = (Finset.univ.filter fun j : Fin m => t < hC.eigenvalues j).card := by
      rw [hC.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
      rfl

/-- Helper for Chapter05 Theorem 5.5.5: the adapted-basis block model already yields the
universal shifted upper comparison `B_(i+1) ≤ S_i` for the self-BFGS endpoint. -/
private lemma bfgsSelfShiftedUpper_of_blockModel
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : 0 < dotProduct r (S.mulVec r))
    (i : Fin m) :
    let hB : (bfgsInverseUpdate S r r).IsHermitian :=
      bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
    hB.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
      hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  have hr_ne : r ≠ 0 := by
    -- A nonzero Euclidean norm denominator forces the secant direction itself to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  rcases exists_orthonormalBasis_last_eq_normalized (m := m) hr_ne with ⟨b, hbLast⟩
  let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
  let hMB : MB.IsHermitian := by
    -- Changing to the adapted orthonormal basis preserves Hermitian symmetry of the endpoint.
    simpa [MB] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB))
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  let hMS : MS.IsHermitian := by
    -- The same adapted basis transport preserves Hermitian symmetry of the owner itself.
    simpa [MS] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS))
  let C := MS.submatrix Fin.castSucc Fin.castSucc
  let hC : C.IsHermitian := castSuccPrincipalCompression_isHermitian hMS
  let B0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hB0 : B0.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
  have hModelChar :
      MB.charpoly = B0.charpoly := by
    have hMBChar :
        MB.charpoly = (Polynomial.X - 1) * C.charpoly := by
      -- The adapted-basis endpoint has the explicit block characteristic polynomial.
      simpa [MB, MS, C] using adaptedBasis_bfgsSelf_charpolyFactor hS r hrr hrSr.ne' hbLast
    have hB0Char :
        B0.charpoly = (Polynomial.X - 1) * C.charpoly := by
      -- The explicit block model has the same characteristic polynomial by direct block
      -- factorization.
      calc
        B0.charpoly =
            (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly := by
          change
            (Matrix.reindex finSumFinEquiv finSumFinEquiv
                (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))).charpoly =
              (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)).charpoly
          simpa using
            (Matrix.charpoly_reindex finSumFinEquiv
              (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)))
        _ = C.charpoly * (1 : Matrix (Fin 1) (Fin 1) ℝ).charpoly := by
          simpa using
            Matrix.charpoly_fromBlocks_zero₂₁
              C (0 : Matrix (Fin m) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        _ = (Polynomial.X - 1) * C.charpoly := by
          rw [Matrix.charpoly_one, Fintype.card_fin, pow_one, mul_comm]
    rw [hMBChar, hB0Char]
  have hEndpointTransport :
      hMB.eigenvalues₀ (Fin.cast (by simp) i.succ) =
        hB0.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    obtain ⟨hcard, hPoint⟩ :=
      orderedEigenvalues0_eq_of_charpolyEq_at
        hMB hB0 hModelChar (Fin.cast (by simp) i.succ)
    have hcardEq :
        hcard =
          (by simp :
            Fintype.card (Fin (m + 1)) = Fintype.card (Fin (m + 1))) := by
      apply Subsingleton.elim
    cases hcardEq
    -- The hidden eigenvalue slots now agree because the adapted endpoint and the block model have
    -- the same characteristic polynomial.
    simpa [hMB, hB0] using hPoint
  have hEndpointVisible :
      hB.eigenvalues₀ (Fin.cast (by simp) i.succ) =
        hMB.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    have hChar :
        MB.charpoly = (bfgsInverseUpdate S r r).charpoly := by
      -- Coordinate changes preserve the endpoint characteristic polynomial.
      calc
        MB.charpoly = (bfgsInverseUpdate S r r).toEuclideanLin.charpoly := by
          simpa [MB] using
            LinearMap.charpoly_toMatrix (bfgsInverseUpdate S r r).toEuclideanLin b.toBasis
        _ = (bfgsInverseUpdate S r r).charpoly := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
          simpa using
            Matrix.charpoly_toLin (bfgsInverseUpdate S r r)
              ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis)
    obtain ⟨hcard, hPoint⟩ :=
      orderedEigenvalues0_eq_of_charpolyEq_at
        hMB hB hChar (Fin.cast (by simp) i.succ)
    have hcardEq :
        hcard =
          (by simp :
            Fintype.card (Fin (m + 1)) = Fintype.card (Fin (m + 1))) := by
      apply Subsingleton.elim
    cases hcardEq
    -- After identifying the trivial card transport, the adapted-basis and original endpoint slots
    -- coincide.
    simpa [hMB, hB] using hPoint.symm
  have hOwnerVisible :
      hMS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) =
        hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    have hChar : MS.charpoly = S.charpoly := by
      -- Coordinate changes preserve the owner characteristic polynomial as well.
      calc
        MS.charpoly = S.toEuclideanLin.charpoly := by
          simpa [MS] using LinearMap.charpoly_toMatrix S.toEuclideanLin b.toBasis
        _ = S.charpoly := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
          simpa using Matrix.charpoly_toLin S
            ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis)
    obtain ⟨hcard, hPoint⟩ :=
      orderedEigenvalues0_eq_of_charpolyEq_at
        hMS hS hChar (Fin.cast (by simp) (Fin.castSucc i))
    have hcardEq :
        hcard =
          (by simp :
            Fintype.card (Fin (m + 1)) = Fintype.card (Fin (m + 1))) := by
      apply Subsingleton.elim
    cases hcardEq
    -- After identifying the trivial card transport, the adapted-basis and original owner slots
    -- coincide.
    simpa [MS, hMS] using hPoint
  have hModelUpper :
      hB0.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hC.eigenvalues₀ (Fin.cast (by simp) i) := by
    -- The explicit block model interlaces with its visible compression in the expected shifted
    -- way.
    simpa [B0, hB0] using (fromBlocksCompressionOneReindex_orderedInterlacing hC i).1
  have hCompressionUpper :
      hC.eigenvalues₀ (Fin.cast (by simp) i) ≤
        hMS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- The compression of the adapted-basis owner interlaces with the owner at the same visible
    -- predecessor slot.
    simpa [C, hC] using (castSuccPrincipalCompressionOrderedInterlacing (A := MS) hMS i).2
  -- Compose the endpoint-model transport with the two interlacing steps and then transport the
  -- owner spectrum back to `S`.
  calc
    hB.eigenvalues₀ (Fin.cast (by simp) i.succ)
        = hMB.eigenvalues₀ (Fin.cast (by simp) i.succ) := hEndpointVisible
    _ = hB0.eigenvalues₀ (Fin.cast (by simp) i.succ) := hEndpointTransport
    _ ≤ hC.eigenvalues₀ (Fin.cast (by simp) i) := hModelUpper
    _ ≤ hMS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := hCompressionUpper
    _ = hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := hOwnerVisible

/-- Helper for Chapter05 Theorem 5.5.5: a lower scalar-matrix bound on a Hermitian owner forces
every indexed ordered eigenvalue to lie above the same scalar. -/
lemma hermitianEigenvalue_ge_of_lowerScalarBound
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {lambdaMin : ℝ}
    (hLower : (A - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) (i : Fin n) :
    lambdaMin ≤ hA.eigenvalues i := by
  let e : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i
  have he_norm : dotProduct e e = 1 := by
    -- The Hermitian eigenvector basis is orthonormal, so the chosen eigenvector has unit norm.
    have he_sq : dotProduct e e = ‖e‖ ^ (2 : ℕ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e, dotProduct, pow_two]
    have he_normOne : ‖e‖ = 1 := by
      simpa [e] using hA.eigenvectorBasis.norm_eq_one i
    nlinarith [he_sq, he_normOne]
  have heval :
      0 ≤ dotProduct e (((A - lambdaMin • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec e)) :=
    hLower.dotProduct_mulVec_nonneg e
  -- Evaluate the lower scalar bound on the normalized eigenvector and read off the eigenvalue.
  simpa [e, Matrix.sub_mulVec, dotProduct_sub, scalarIdentity_dotProduct_mulVec,
    hA.mulVec_eigenvectorBasis i, dotProduct_smul, he_norm] using heval

/-- Helper for Chapter05 Theorem 5.5.5: an upper scalar-matrix bound on a Hermitian owner forces
every indexed ordered eigenvalue to lie below the same scalar. -/
lemma hermitianEigenvalue_le_of_upperScalarBound
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) {lambdaMax : ℝ}
    (hUpper : (lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef) (i : Fin n) :
    hA.eigenvalues i ≤ lambdaMax := by
  let e : EuclideanSpace ℝ (Fin n) := hA.eigenvectorBasis i
  have he_norm : dotProduct e e = 1 := by
    -- The Hermitian eigenvector basis is orthonormal, so the chosen eigenvector has unit norm.
    have he_sq : dotProduct e e = ‖e‖ ^ (2 : ℕ) := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [e, dotProduct, pow_two]
    have he_normOne : ‖e‖ = 1 := by
      simpa [e] using hA.eigenvectorBasis.norm_eq_one i
    nlinarith [he_sq, he_normOne]
  have heval :
      0 ≤ dotProduct e (((lambdaMax • (1 : Matrix (Fin n) (Fin n) ℝ) - A).mulVec e)) :=
    hUpper.dotProduct_mulVec_nonneg e
  -- Evaluate the upper scalar bound on the normalized eigenvector and read off the eigenvalue.
  simpa [e, Matrix.sub_mulVec, dotProduct_sub, scalarIdentity_dotProduct_mulVec,
    hA.mulVec_eigenvectorBasis i, dotProduct_smul, he_norm] using heval

/-- Helper for Chapter05 Theorem 5.5.5: the DFP lower-slot shift and the SSVM sandwich already
give the left-visible lower interlacing bound on the scaled owner. -/
lemma ssvmSelfShiftedLowerBound_scaledOwner
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1))) {φ : ℝ}
    (hrr : dotProduct r r ≠ 0) (hrSr : 0 < dotProduct r (S.mulVec r))
    (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (i : Fin m) :
    let hM : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hS r φ 1
    hS.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
      hM.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
  let hM : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  have hLowerD :
      hS.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- The DFP endpoint already supplies the shifted lower interlacing inequality.
    simpa [hD] using dfpSelfShiftedLowerBound_scaledOwner hS r hrr hrSr i
  have hSandwich :
      hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) ≤
        hM.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- The interior SSVM point stays above the DFP endpoint at the same ordered slot.
    simpa [hD, hM] using
      (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hrSr (Fin.castSucc i)).1
  exact le_trans hLowerD hSandwich

/-- Helper for Chapter05 Theorem 5.5.5: explicit unitary conjugation preserves the characteristic
polynomial. -/
lemma starUnitaryConjCharpoly_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix.unitaryGroup ι ℝ) (M : Matrix ι ι ℝ) :
    ((star (Q : Matrix ι ι ℝ)) * M * Q).charpoly = M.charpoly := by
  -- Cycle the unitary factor to the front, then cancel the unitary identity
  -- `Q * star Q = 1`.
  rw [Matrix.charpoly_mul_comm, ← mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self,
    one_mul]

/-- Helper for Chapter05 Theorem 5.5.5: reversing the complementary predecessor slot in
`Fin (m + 1)` recovers the original successor slot. -/
private lemma finRev_castSucc_rev_eq_succ {m : ℕ} (i : Fin m) :
    Fin.rev (Fin.castSucc (Fin.rev i)) = i.succ := by
  apply Fin.ext
  simp [Fin.rev]
  omega

/-- Helper for Chapter05 Theorem 5.5.5: reversing the successor slot in `Fin (m + 1)` lands on
the complementary predecessor slot. -/
private lemma finRev_succ_eq_castSucc_rev {m : ℕ} (i : Fin m) :
    Fin.rev i.succ = Fin.castSucc (Fin.rev i) := by
  apply Fin.ext
  simp [Fin.rev]

/-- Helper for Chapter05 Theorem 5.5.5: reversing the complementary successor slot in
`Fin (m + 1)` recovers the original predecessor slot. -/
private lemma finRev_revSucc_eq_castSucc {m : ℕ} (i : Fin m) :
    Fin.rev (Fin.rev i).succ = Fin.castSucc i := by
  apply Fin.ext
  simp [Fin.rev]
  omega

/-- Helper for Chapter05 Theorem 5.5.5: the hidden ordered eigenvalues of a positive-definite
inverse owner are the reciprocals of the original hidden ordered eigenvalues in reverse order. -/
private lemma posDefInverseEigenvalues_reciprocal_rev
    {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ} (hSPosDef : S.PosDef) (i : Fin k) :
    let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
    hInv.eigenvalues₀ (Fin.cast (by simp) i) =
      (hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i)))⁻¹ := by
  let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
  let U : Matrix.unitaryGroup (Fin k) ℝ := hSPosDef.isHermitian.eigenvectorUnitary
  let visible : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    { toFun := Fin.cast (Fintype.card_fin k).symm
      invFun := Fin.cast (Fintype.card_fin k)
      left_inv := by
        intro j
        simp
      right_inv := by
        intro j
        simp }
  let hidden : Fin k ≃ Fin (Fintype.card (Fin k)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  let p : Fin k ≃ Fin k := (Fin.revPerm.trans visible).trans hidden.symm
  let d : Fin k → ℝ := fun j ↦
    (hSPosDef.isHermitian.eigenvalues₀ (visible (Fin.rev j)))⁻¹
  let dVisible : Fin k → ℝ := fun j ↦
    (hSPosDef.isHermitian.eigenvalues₀ (hidden j))⁻¹
  let hD : (Matrix.diagonal d).IsHermitian := Matrix.isHermitian_diagonal d
  have hdAnti : Antitone d := by
    intro a b hab
    have hRev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
    have hEig :
        hSPosDef.isHermitian.eigenvalues₀ (visible (Fin.rev a)) ≤
          hSPosDef.isHermitian.eigenvalues₀ (visible (Fin.rev b)) := by
      exact hSPosDef.isHermitian.eigenvalues₀_antitone (by simpa [visible] using hRev)
    have hPosA : 0 < hSPosDef.isHermitian.eigenvalues₀ (visible (Fin.rev a)) := by
      simpa [visible] using posDefHiddenEigenvalues0_pos hSPosDef (Fin.rev a)
    have hPosB : 0 < hSPosDef.isHermitian.eigenvalues₀ (visible (Fin.rev b)) := by
      simpa [visible] using posDefHiddenEigenvalues0_pos hSPosDef (Fin.rev b)
    -- Inverting a positive antitone sequence read in reverse makes it antitone again.
    simpa [d] using (inv_le_inv₀ hPosB hPosA).2 hEig
  have hDiagInv :
      (star (U : Matrix (Fin k) (Fin k) ℝ)) * S⁻¹ * (U : Matrix (Fin k) (Fin k) ℝ) =
        Matrix.diagonal dVisible := by
    simpa [U, dVisible, posDefEigenvalues_def, eigenvalues_eq_eigenvalues0_cast] using
      star_eigenvectorUnitary_mul_inv_mul_eigenvectorUnitary (G := S) (hG := hSPosDef)
  have hReindex :
      Matrix.reindex p p (Matrix.diagonal d) = Matrix.diagonal dVisible := by
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [Matrix.reindex_apply, Matrix.diagonal, d, dVisible, p, hidden, visible]
    · simp [Matrix.reindex_apply, Matrix.diagonal, d, dVisible, p, hidden, visible, hab]
  have hChar : S⁻¹.charpoly = (Matrix.diagonal d).charpoly := by
    calc
      S⁻¹.charpoly =
          ((star (U : Matrix (Fin k) (Fin k) ℝ)) * S⁻¹ * (U : Matrix (Fin k) (Fin k) ℝ)).charpoly := by
        symm
        exact starUnitaryConjCharpoly_eq U S⁻¹
      _ = (Matrix.diagonal dVisible).charpoly := by
        rw [hDiagInv]
      _ = (Matrix.reindex p p (Matrix.diagonal d)).charpoly := by
        rw [← hReindex]
      _ = (Matrix.diagonal d).charpoly := by
        rw [Matrix.charpoly_reindex]
  obtain ⟨hcard, hPoint⟩ :=
    orderedEigenvalues0_eq_of_charpolyEq_at hInv hD hChar (Fin.cast (by simp) i)
  have hcardEq :
      hcard =
        (by simp :
          Fintype.card (Fin k) = Fintype.card (Fin k)) := by
    apply Subsingleton.elim
  cases hcardEq
  have hDiagPoint :
      hD.eigenvalues₀ (Fin.cast (by simp) i) = d i := by
    -- The reversed reciprocal diagonal model is already antitone.
    simpa [hD, d, visible] using diagonalEigenvalues0_eq_at hdAnti i
  simpa [d, visible] using hPoint.trans hDiagPoint

/-- Helper for Chapter05 Theorem 5.5.5: positive scaling of a Hermitian owner scales each hidden
ordered eigenvalue at every hidden index. -/
lemma scaledOwnerHiddenOrderedEigenvalues0_eq
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) {γ : ℝ} (hγ : 0 < γ)
    (j : Fin (Fintype.card (Fin n))) :
    let hS : (γ • R).IsHermitian :=
      show (γ • R).IsHermitian by
        have hRsymm : R.IsSymm := by
          simpa [Matrix.isHermitian_iff_isSymm] using hR
        simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
    hS.eigenvalues₀ j = γ * hR.eigenvalues₀ j := by
  let hS : (γ • R).IsHermitian :=
    show (γ • R).IsHermitian by
      have hRsymm : R.IsSymm := by
        simpa [Matrix.isHermitian_iff_isSymm] using hR
      simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let d0 : Fin (Fintype.card (Fin n)) → ℝ := fun j ↦ γ * hR.eigenvalues₀ j
  let hD : (Matrix.diagonal d0).IsHermitian := Matrix.isHermitian_diagonal d0
  have hPublicChar :
      (γ • R).charpoly =
        (Matrix.diagonal (fun j : Fin n ↦ γ * hR.eigenvalues j)).charpoly := by
    let Q : Matrix.unitaryGroup (Fin n) ℝ := hR.eigenvectorUnitary
    have hDiag :
        (star (Q : Matrix (Fin n) (Fin n) ℝ)) * (γ • R) * Q =
          Matrix.diagonal (fun j : Fin n ↦ γ * hR.eigenvalues j) := by
      have hDiag0 :
          (star (Q : Matrix (Fin n) (Fin n) ℝ)) * R * Q = Matrix.diagonal hR.eigenvalues := by
        -- The Hermitian eigenbasis diagonalizes `R` explicitly.
        simpa [Unitary.conjStarAlgAut_apply] using hR.conjStarAlgAut_star_eigenvectorUnitary
      calc
        (star (Q : Matrix (Fin n) (Fin n) ℝ)) * (γ • R) * Q = γ • ((star (Q : Matrix (Fin n) (Fin n) ℝ)) * R * Q) := by
          simp [Matrix.smul_mul, Matrix.mul_smul, mul_assoc]
        _ = γ • Matrix.diagonal hR.eigenvalues := by
          rw [hDiag0]
        _ = Matrix.diagonal (fun j : Fin n ↦ γ * hR.eigenvalues j) := by
          -- Scaling a diagonal matrix scales each diagonal entry and nothing else.
          ext a b
          by_cases hab : a = b
          · subst hab
            simp
          · simp [Matrix.diagonal, hab]
    calc
      (γ • R).charpoly = ((star (Q : Matrix (Fin n) (Fin n) ℝ)) * (γ • R) * Q).charpoly := by
        symm
        exact starUnitaryConjCharpoly_eq Q (γ • R)
      _ = (Matrix.diagonal (fun j : Fin n ↦ γ * hR.eigenvalues j)).charpoly := by
        rw [hDiag]
  have hReindex :
      Matrix.reindex e e (Matrix.diagonal d0) =
        Matrix.diagonal (fun j : Fin n ↦ γ * hR.eigenvalues j) := by
    -- Reindex the hidden ordered diagonal model to the visible `Fin n` owner.
    ext a b
    by_cases hab : a = b
    · subst hab
      simp [d0, e, Matrix.IsHermitian.eigenvalues]
    · simp [Matrix.reindex_apply, Matrix.diagonal, hab, d0]
  have hChar : (γ • R).charpoly = (Matrix.diagonal d0).charpoly := by
    calc
      (γ • R).charpoly =
          (Matrix.diagonal (fun j : Fin n ↦ γ * hR.eigenvalues j)).charpoly := hPublicChar
      _ = (Matrix.reindex e e (Matrix.diagonal d0)).charpoly := by
        rw [← hReindex]
      _ = (Matrix.diagonal d0).charpoly := by
        rw [Matrix.charpoly_reindex]
  have hd0 : Antitone d0 := by
    intro a b hab
    -- Positive scaling preserves the antitone ordering of the Hermitian eigenvalue list.
    exact mul_le_mul_of_nonneg_left (hR.eigenvalues₀_antitone hab) hγ.le
  obtain ⟨hcard, hPoint⟩ :=
    orderedEigenvalues0_eq_of_charpolyEq_at hS hD hChar j
  have hcardEq :
      hcard =
        (by simp :
          Fintype.card (Fin n) = Fintype.card (Fin (Fintype.card (Fin n)))) := by
    apply Subsingleton.elim
  cases hcardEq
  have hDiagPoint :
      hD.eigenvalues₀ (Fin.cast (by simp) j) = d0 j := by
    -- On an antitone diagonal model, the ordered eigenvalue list is the diagonal itself.
    simpa [hD, d0] using diagonalEigenvalues0_eq_at hd0 j
  -- Repackage the local hidden-coordinate computation back into the statement's `let hS`.
  simpa [hS] using calc
    hS.eigenvalues₀ j = hD.eigenvalues₀ (Fin.cast (by simp) j) := hPoint
    _ = d0 j := hDiagPoint
    _ = γ * hR.eigenvalues₀ j := rfl

/-- Helper for Chapter05 Theorem 5.5.5: changing to an orthonormal basis preserves the hidden
ordered eigenvalue list of a Hermitian owner. -/
private lemma adaptedBasisHiddenOrderedEigenvalues0_eq
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian)
    {b : OrthonormalBasis (Fin (m + 1)) ℝ (EuclideanSpace ℝ (Fin (m + 1)))}
    (j : Fin (Fintype.card (Fin (m + 1)))) :
    let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
    let hMS : MS.IsHermitian := by
      -- Transport Hermitian symmetry of `S` through the chosen orthonormal basis once.
      simpa [MS] using
        ((LinearMap.isHermitian_toMatrix_iff b).2
          (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS))
    hMS.eigenvalues₀ j = hS.eigenvalues₀ (Fin.cast (by simp) j) := by
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  let hMS : MS.IsHermitian := by
    -- The matrix of a symmetric operator in an orthonormal basis is Hermitian.
    simpa [MS] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS))
  have hChar : MS.charpoly = S.charpoly := by
    -- Coordinate changes preserve the characteristic polynomial.
    calc
      MS.charpoly = S.toEuclideanLin.charpoly := by
        simpa [MS] using LinearMap.charpoly_toMatrix S.toEuclideanLin b.toBasis
      _ = S.charpoly := by
        rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
        simpa using
          Matrix.charpoly_toLin S ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis)
  obtain ⟨hcard, hPoint⟩ :=
    orderedEigenvalues0_eq_of_charpolyEq_at hMS hS hChar j
  have hcardEq :
      hcard =
        (by simp :
          Fintype.card (Fin (m + 1)) = Fintype.card (Fin (m + 1))) := by
    apply Subsingleton.elim
  cases hcardEq
  -- After the canonical card transport is identified with `rfl`, the selected hidden slots agree.
  simpa [MS, hMS] using hPoint

/-- Helper for Chapter05 Theorem 5.5.5: positive scaling of a Hermitian owner scales each ordered
eigenvalue by the same factor. -/
lemma scaledOwnerOrderedEigenvalues0_eq
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) {γ : ℝ} (hγ : 0 < γ) (i : Fin n) :
    let hS : (γ • R).IsHermitian :=
      show (γ • R).IsHermitian by
        have hRsymm : R.IsSymm := by
          simpa [Matrix.isHermitian_iff_isSymm] using hR
        simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
    hS.eigenvalues₀ (Fin.cast (by simp) i) =
      γ * hR.eigenvalues₀ (Fin.cast (by simp) i) := by
  let hS : (γ • R).IsHermitian :=
    show (γ • R).IsHermitian by
      have hRsymm : R.IsSymm := by
        simpa [Matrix.isHermitian_iff_isSymm] using hR
      simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  simpa [hS] using
    scaledOwnerHiddenOrderedEigenvalues0_eq hR hγ (Fin.cast (by simp) i)

/-- Helper for Chapter05 Theorem 5.5.5: positive scaling of a Hermitian owner scales the visible
ordered eigenvalue API as well. -/
lemma scaledOwnerOrderedEigenvaluesVisibleEq
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) {γ : ℝ} (hγ : 0 < γ) (i : Fin n) :
    let hS : (γ • R).IsHermitian :=
      show (γ • R).IsHermitian by
        have hRsymm : R.IsSymm := by
          simpa [Matrix.isHermitian_iff_isSymm] using hR
        simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
    hS.eigenvalues i = γ * hR.eigenvalues i := by
  let hS : (γ • R).IsHermitian :=
    show (γ • R).IsHermitian by
      have hRsymm : R.IsSymm := by
        simpa [Matrix.isHermitian_iff_isSymm] using hR
      simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  change hS.eigenvalues i = γ * hR.eigenvalues i
  let j : Fin (Fintype.card (Fin n)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm i
  -- Transport the hidden ordered scaling theorem back to the public `eigenvalues` API.
  rw [eigenvalues_eq_eigenvalues0_cast hS i, eigenvalues_eq_eigenvalues0_cast hR i]
  simpa [j, hS] using scaledOwnerHiddenOrderedEigenvalues0_eq hR hγ j

/-- Helper for Chapter05 Theorem 5.5.5: on the scaled owner `γ • R`, the remaining spectral work
already includes the ordered eigenvalue witness `1` and the predecessor-side visible lower
interlacing inequalities. -/
private lemma ssvmSelfVisibleLowerWitness_scaledOwner
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    (∃ t : Fin (Fintype.card (Fin n)), hRφ.eigenvalues₀ t = 1) ∧
      (∀ i : ℕ, ∀ hi : i + 1 < n,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
  -- Route correction: extract the already verified part of the scaled-owner frontier before
  -- requesting any new compression/interlacing input.
  let S : Matrix (Fin n) (Fin n) ℝ := γ • R
  have hS : S.IsHermitian := by
    -- Positive real scaling preserves Hermitian symmetry of the owner.
    have hRsymm : R.IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR
    simpa [S, Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  have hScaledCurvature :
      0 < dotProduct r (S.mulVec r) :=
    scaledSelfCurvature_pos r hγ hrRr
  let hSφ : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  have hOneIndex : ∃ t : Fin (Fintype.card (Fin n)), hSφ.eigenvalues₀ t = 1 := by
    -- Reuse the standalone ordered witness of the distinguished eigenvalue `1`.
    simpa [S, hSφ] using
      ssvmInverseUpdate_self_scaled_exists_eigenvalue_one_index hR r φ hrr hrRr hγ
  have hVisiblePrevLowerScaled :
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
          hSφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi
    cases n with
    | zero =>
        omega
    | succ m =>
        have hiFin : i < m := by
          omega
        let ii : Fin m := ⟨i, hiFin⟩
        have hLowerS :
            hS.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
              hSφ.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
            -- The DFP lower-slot shift and the SSVM sandwich already prove the predecessor-side
            -- lower visible inequality on the scaled owner.
            simpa [hSφ] using
              ssvmSelfShiftedLowerBound_scaledOwner hS r hrr hScaledCurvature hφ ii
        have hScale :
            hS.eigenvalues₀ (Fin.cast (by simp) ii.succ) =
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ii.succ) := by
          -- Transport the scaled-owner eigenvalue back to the original owner once.
          simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ ii.succ
        have hSuccEq : ii.succ = ⟨i + 1, hi⟩ := by
          apply Fin.ext
          rfl
        have hCastSuccEq :
            (Fin.castSucc ii : Fin (m + 1)) = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
          apply Fin.ext
          rfl
        -- Normalize the local `Fin` spellings back to the visible indices used by the target.
        simpa [hSuccEq, hCastSuccEq] using hScale.symm.trans_le hLowerS
  exact ⟨hOneIndex, hVisiblePrevLowerScaled⟩

/-- Helper for Chapter05 Theorem 5.5.5: in the top regime, the interval theorem from
Theorem 5.5.2 already forces every updated ordered eigenvalue of the scaled owner to lie below
`1`. -/
private lemma ssvmSelfTopAll_le_one_scaledOwner
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩))
    (hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    ∀ i : Fin n, hRφ.eigenvalues₀ (Fin.cast (by simp) i) ≤ 1 := by
  let S : Matrix (Fin n) (Fin n) ℝ := γ • R
  have hS : S.IsHermitian := by
    -- Positive real scaling preserves Hermitian symmetry of the owner.
    have hRsymm : R.IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR
    simpa [S, Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  have hScaledCurvature :
      0 < dotProduct r (S.mulVec r) :=
    scaledSelfCurvature_pos r hγ hrRr
  let hUpdate : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  change ∀ j : Fin n, hUpdate.eigenvalues₀ (Fin.cast (by simp) j) ≤ 1
  let eVisible : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let refVals : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ γ * hR.eigenvalues₀ k
  let topHidden : Fin (Fintype.card (Fin n)) := Fin.cast (by simp) ⟨0, hn⟩
  let lastHidden : Fin (Fintype.card (Fin n)) :=
    Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩
  have hRefAnti : Antitone refVals := by
    intro a b hab
    -- Positive scaling preserves the hidden ordered eigenvalue ordering.
    exact mul_le_mul_of_nonneg_left (hR.eigenvalues₀_antitone hab) hγ.le
  have hLastHiddenPos : 0 < refVals lastHidden := by
    -- The top-regime interval still starts at the positive last scaled eigenvalue.
    simpa [refVals, lastHidden] using hScaledLastPos
  have hFirstHidden : refVals topHidden ≤ 1 := by
    -- The top visible hypothesis is the hidden first-slot upper bound.
    simpa [refVals, topHidden] using hFirst
  have hBounds : ∀ u : Fin n, hS.eigenvalues u ∈ Set.Icc (refVals lastHidden) 1 := by
    intro u
    let k : Fin (Fintype.card (Fin n)) := eVisible.symm u
    have hEq : hS.eigenvalues u = refVals k := by
      have hEqHidden : hS.eigenvalues₀ k = refVals k := by
        -- First prove the hidden ordered equality at the matching hidden index.
        simpa [refVals, hS, k] using
          scaledOwnerHiddenOrderedEigenvalues0_eq hR hγ k
      -- Then rewrite the visible eigenvalue through that hidden index.
      rw [eigenvalues_eq_eigenvalues0_cast hS u]
      simpa [k] using hEqHidden
    have hkLast : k ≤ lastHidden := by
      have hkLast' : k.1 ≤ n - 1 := by
        simpa using Nat.le_pred_of_lt (by simpa using k.isLt)
      exact hkLast'
    have hLower : refVals lastHidden ≤ refVals k := hRefAnti hkLast
    have hUpper : refVals k ≤ 1 := by
      exact le_trans (hRefAnti (by exact show topHidden ≤ k from Nat.zero_le _)) hFirstHidden
    exact ⟨by simpa [hEq] using hLower, by simpa [hEq] using hUpper⟩
  have hOne : 1 ∈ Set.Icc (refVals lastHidden) 1 := by
    refine ⟨?_, le_rfl⟩
    exact le_trans (hRefAnti (by exact show topHidden ≤ lastHidden from Nat.zero_le _)) hFirstHidden
  have hVisibleAll : ∀ u : Fin n, hUpdate.eigenvalues u ≤ 1 := by
    intro u
    -- Apply the interval theorem from Theorem 5.5.2 to the scaled owner `S := γ • R`.
    simpa [S, hUpdate] using
      (ssvmInverseUpdate_self_one_eigenvalues_mem_Icc
        hS r hrr hScaledCurvature.ne'
        hLastHiddenPos hOne hBounds hφ u).2
  intro j
  let hidden : Fin (Fintype.card (Fin n)) := Fin.cast (by simp) j
  have hVisible : hUpdate.eigenvalues (eVisible hidden) ≤ 1 := hVisibleAll (eVisible hidden)
  -- Evaluate the visible theorem at the visible index corresponding to the target hidden slot.
  simpa [hUpdate, hidden, eVisible, Matrix.IsHermitian.eigenvalues] using hVisible

/-- Helper for Chapter05 Theorem 5.5.5: on slots where the owner eigenvalue is still at least
`1`, the self-BFGS endpoint stays below the same visible predecessor slot. -/
private lemma bfgsSelfSameIndexUpper_of_oneLe
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : 0 < dotProduct r (S.mulVec r))
    (i : Fin m)
    (hOneLe :
      1 ≤ hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i))) :
    let hB : (bfgsInverseUpdate S r r).IsHermitian :=
      bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
    hB.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) ≤
      hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  have hr_ne : r ≠ 0 := by
    -- A nonzero Euclidean norm denominator forces the secant direction itself to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  rcases exists_orthonormalBasis_last_eq_normalized (m := m) hr_ne with ⟨b, hbLast⟩
  let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
  let hMB : MB.IsHermitian := by
    -- Changing to the adapted orthonormal basis preserves Hermitian symmetry of the endpoint.
    simpa [MB] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB))
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  let hMS : MS.IsHermitian := by
    -- The same adapted basis transport preserves Hermitian symmetry of the owner itself.
    simpa [MS] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS))
  let C := MS.submatrix Fin.castSucc Fin.castSucc
  let hC : C.IsHermitian := castSuccPrincipalCompression_isHermitian hMS
  let B0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hB0 : B0.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
  let t : ℝ := hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i))
  have hModelChar :
      (bfgsInverseUpdate S r r).charpoly = B0.charpoly := by
    have hBasisChar :
        (bfgsInverseUpdate S r r).charpoly = MB.charpoly := by
      calc
        (bfgsInverseUpdate S r r).charpoly =
            (bfgsInverseUpdate S r r).toEuclideanLin.charpoly := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
          simpa using
            Matrix.charpoly_toLin (bfgsInverseUpdate S r r)
              ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis)
        _ = MB.charpoly := by
          symm
          simpa [MB] using
            LinearMap.charpoly_toMatrix (bfgsInverseUpdate S r r).toEuclideanLin b.toBasis
    have hMBChar :
        MB.charpoly = (Polynomial.X - 1) * C.charpoly := by
      -- The adapted-basis endpoint has the explicit block characteristic polynomial.
      simpa [MB, MS, C] using adaptedBasis_bfgsSelf_charpolyFactor hS r hrr hrSr.ne' hbLast
    have hB0Char :
        B0.charpoly = (Polynomial.X - 1) * C.charpoly := by
      -- The canonical block model has the same factorization by direct block decomposition.
      simpa [B0] using fromBlocksCompressionOneReindex_charpolyFactor (C := C)
    calc
      (bfgsInverseUpdate S r r).charpoly = MB.charpoly := hBasisChar
      _ = (Polynomial.X - 1) * C.charpoly := hMBChar
      _ = B0.charpoly := hB0Char.symm
  have hCompressionUpper :
      hC.eigenvalues₀ (Fin.cast (by simp) i) ≤ t := by
    have hInterlace :
        hC.eigenvalues₀ (Fin.cast (by simp) i) ≤
          hMS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
      -- The compression interlaces with the adapted-basis owner at the predecessor slot.
      simpa [C, hC] using (castSuccPrincipalCompressionOrderedInterlacing (A := MS) hMS i).2
    have hOwnerHidden :
        hMS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) = t := by
      simpa [MS, hMS, t] using
        adaptedBasisHiddenOrderedEigenvalues0_eq
          (S := S) hS (b := b) (Fin.cast (by simp) (Fin.castSucc i))
    -- Transport the adapted-basis owner slot back to the original hidden owner spectrum.
    exact hInterlace.trans_eq hOwnerHidden
  have hCountEndpoint :
      (Finset.univ.filter fun j : Fin (m + 1) => t < hB.eigenvalues j).card =
        (Finset.univ.filter fun j : Fin (m + 1) => t < hB0.eigenvalues j).card := by
    -- The endpoint and the explicit block model have the same characteristic polynomial.
    exact hermitianStrictAboveVisibleCount_eq_of_charpolyEq hB hB0 hModelChar t
  have hCountCompression :
      (Finset.univ.filter fun j : Fin m => t < hC.eigenvalues j).card ≤ i := by
    let fC : Fin m → ℝ := fun j ↦ hC.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
    have hCanti : Antitone fC := hiddenHermitianEigenvalues_antitone hC
    have hHiddenBudget :
        (Finset.univ.filter fun j : Fin m => t < fC j).card ≤ i := by
      have hSubset :
          (Finset.univ.filter fun j : Fin m => t < fC j) ⊆
            (Finset.univ.filter fun j : Fin m => fC i < fC j) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_le_of_lt (by simpa [fC] using hCompressionUpper) hj
      exact (Finset.card_le_card hSubset).trans (antitoneStrictAboveCount_le hCanti i)
    have hVisibleEq :
        (Finset.univ.filter fun j : Fin m => t < hC.eigenvalues j).card =
          (Finset.univ.filter fun j : Fin m => t < fC j).card := by
      rw [← finThresholdSet_ncard_eq_filterCard (P := fun j : Fin m => t < hC.eigenvalues j)]
      rw [hermitianThresholdCount_eq_hiddenFilterCard (hM := hC) (R := fun x => t < x)]
    calc
      (Finset.univ.filter fun j : Fin m => t < hC.eigenvalues j).card =
          (Finset.univ.filter fun j : Fin m => t < fC j).card := hVisibleEq
      _ ≤ i := by simpa [fC] using hHiddenBudget
  have hHiddenUpper :
      hB.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) ≤ t := by
    let fB : Fin (m + 1) → ℝ := fun j ↦ hB.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm j)
    have hBanti : Antitone fB := hiddenHermitianEigenvalues_antitone hB
    have hEndpointBudget :
        (Finset.univ.filter fun j : Fin (m + 1) => t < fB j).card ≤ i := by
      have hVisibleEq :
          (Finset.univ.filter fun j : Fin (m + 1) => t < hB.eigenvalues j).card =
            (Finset.univ.filter fun j : Fin (m + 1) => t < fB j).card := by
        rw [← finThresholdSet_ncard_eq_filterCard (P := fun j : Fin (m + 1) => t < hB.eigenvalues j)]
        rw [hermitianThresholdCount_eq_hiddenFilterCard (hM := hB) (R := fun x => t < x)]
      rw [← hVisibleEq, hCountEndpoint]
      calc
        (Finset.univ.filter fun j : Fin (m + 1) => t < hB0.eigenvalues j).card =
            (Finset.univ.filter fun j : Fin m => t < hC.eigenvalues j).card := by
          simpa [B0] using
            fromBlocksCompressionOneReindex_strictAboveCount_eq_of_oneLe
              (C := C) hC hOneLe
        _ ≤ i := hCountCompression
    apply not_lt.mp
    intro hgt
    have hTooMany :
        i < (Finset.univ.filter fun j : Fin (m + 1) => t < fB j).card := by
      -- If the endpoint predecessor slot exceeded the owner threshold, too many endpoint
      -- eigenvalues would lie strictly above that threshold.
      simpa [fB, t] using
        (Tuple.lt_card_gt_iff_apply_gt_of_antitone
          (f := fB) (a := t) (j := Fin.castSucc i) hBanti).2 hgt
    exact (not_lt_of_ge hEndpointBudget) hTooMany
  simpa [t] using hHiddenUpper

/-- Helper for Chapter05 Theorem 5.5.5: if the owner successor slot already lies below `1`, then
the self-BFGS endpoint stays below `1` at that same successor slot. -/
private lemma bfgsSelfSameIndexUpper_of_le_one
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hS : S.IsHermitian) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (hrSr : 0 < dotProduct r (S.mulVec r))
    (i : Fin m)
    (hSuccLeOne :
      hS.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤ 1) :
    let hB : (bfgsInverseUpdate S r r).IsHermitian :=
      bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
    hB.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤ 1 := by
  have hr_ne : r ≠ 0 := by
    -- A nonzero Euclidean norm denominator forces the secant direction itself to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  rcases exists_orthonormalBasis_last_eq_normalized (m := m) hr_ne with ⟨b, hbLast⟩
  let MB := LinearMap.toMatrix b.toBasis b.toBasis (bfgsInverseUpdate S r r).toEuclideanLin
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r hrSr.ne'
  let hMB : MB.IsHermitian := by
    -- Changing to the adapted orthonormal basis preserves Hermitian symmetry of the endpoint.
    simpa [MB] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB))
  let MS := LinearMap.toMatrix b.toBasis b.toBasis S.toEuclideanLin
  let hMS : MS.IsHermitian := by
    -- The same adapted basis transport preserves Hermitian symmetry of the owner itself.
    simpa [MS] using
      ((LinearMap.isHermitian_toMatrix_iff b).2
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS))
  let C := MS.submatrix Fin.castSucc Fin.castSucc
  let hC : C.IsHermitian := castSuccPrincipalCompression_isHermitian hMS
  let B0 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks C 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ))
  let hB0 : B0.IsHermitian := fromBlocksCompressionOneReindex_isHermitian hC
  have hModelChar :
      (bfgsInverseUpdate S r r).charpoly = B0.charpoly := by
    have hBasisChar :
        (bfgsInverseUpdate S r r).charpoly = MB.charpoly := by
      calc
        (bfgsInverseUpdate S r r).charpoly =
            (bfgsInverseUpdate S r r).toEuclideanLin.charpoly := by
          rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
          simpa using
            Matrix.charpoly_toLin (bfgsInverseUpdate S r r)
              ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis)
        _ = MB.charpoly := by
          symm
          simpa [MB] using
            LinearMap.charpoly_toMatrix (bfgsInverseUpdate S r r).toEuclideanLin b.toBasis
    have hMBChar :
        MB.charpoly = (Polynomial.X - 1) * C.charpoly := by
      -- The adapted-basis endpoint has the explicit block characteristic polynomial.
      simpa [MB, MS, C] using adaptedBasis_bfgsSelf_charpolyFactor hS r hrr hrSr.ne' hbLast
    have hB0Char :
        B0.charpoly = (Polynomial.X - 1) * C.charpoly := by
      -- The canonical block model has the same factorization by direct block decomposition.
      simpa [B0] using fromBlocksCompressionOneReindex_charpolyFactor (C := C)
    calc
      (bfgsInverseUpdate S r r).charpoly = MB.charpoly := hBasisChar
      _ = (Polynomial.X - 1) * C.charpoly := hMBChar
      _ = B0.charpoly := hB0Char.symm
  have hCompressionCount :
      (Finset.univ.filter fun j : Fin m => (1 : ℝ) < hC.eigenvalues j).card ≤ i.succ := by
    let fC : Fin m → ℝ := fun j ↦ hC.eigenvalues₀ (Fin.cast (Fintype.card_fin m).symm j)
    have hCanti : Antitone fC := hiddenHermitianEigenvalues_antitone hC
    have hHiddenCount :
        (Finset.univ.filter fun j : Fin m => (1 : ℝ) < fC j).card ≤ i.succ := by
      by_cases hiTail : i.1 + 1 < m
      · let inext : Fin m := ⟨i.1 + 1, hiTail⟩
        have hNextInterlace :
            hC.eigenvalues₀ (Fin.cast (by simp) inext) ≤
              hMS.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
          have hNextCast :
              (Fin.castSucc inext : Fin (m + 1)) = i.succ := by
            apply Fin.ext
            simp [inext]
          have hStep :
              hC.eigenvalues₀ (Fin.cast (by simp) inext) ≤
                hMS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc inext)) := by
            simpa [C, hC] using
              (castSuccPrincipalCompressionOrderedInterlacing (A := MS) hMS inext).2
          simpa [hNextCast] using hStep
        have hOwnerHidden :
            hMS.eigenvalues₀ (Fin.cast (by simp) i.succ) =
              hS.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
          simpa [MS, hMS] using
            adaptedBasisHiddenOrderedEigenvalues0_eq
              (S := S) hS (b := b) (Fin.cast (by simp) i.succ)
        have hNextLeOne : fC inext ≤ 1 := by
          exact le_trans (by simpa [fC, inext] using hNextInterlace) (by simpa [hOwnerHidden] using hSuccLeOne)
        have hSubset :
            (Finset.univ.filter fun j : Fin m => (1 : ℝ) < fC j) ⊆
              (Finset.univ.filter fun j : Fin m => fC inext < fC j) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_le_of_lt hNextLeOne hj
        exact (Finset.card_le_card hSubset).trans (antitoneStrictAboveCount_le hCanti inext)
      · have hiLastEq : i.1 + 1 = m := by
          omega
        calc
          (Finset.univ.filter fun j : Fin m => (1 : ℝ) < fC j).card ≤ Fintype.card (Fin m) :=
            Finset.card_le_univ _
          _ = i.succ := by
            simp [hiLastEq]
    have hVisibleEq :
        (Finset.univ.filter fun j : Fin m => (1 : ℝ) < hC.eigenvalues j).card =
          (Finset.univ.filter fun j : Fin m => (1 : ℝ) < fC j).card := by
      rw [← finThresholdSet_ncard_eq_filterCard (P := fun j : Fin m => (1 : ℝ) < hC.eigenvalues j)]
      rw [hermitianThresholdCount_eq_hiddenFilterCard (hM := hC) (R := fun x => (1 : ℝ) < x)]
    calc
      (Finset.univ.filter fun j : Fin m => (1 : ℝ) < hC.eigenvalues j).card =
          (Finset.univ.filter fun j : Fin m => (1 : ℝ) < fC j).card := hVisibleEq
      _ ≤ i.succ := by simpa [fC] using hHiddenCount
  have hEndpointCount :
      (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < hB.eigenvalues j).card ≤ i.succ := by
    calc
      (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < hB.eigenvalues j).card =
          (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < hB0.eigenvalues j).card := by
        exact hermitianStrictAboveVisibleCount_eq_of_charpolyEq hB hB0 hModelChar 1
      _ = (Finset.univ.filter fun j : Fin m => (1 : ℝ) < hC.eigenvalues j).card := by
        simpa [B0] using
          fromBlocksCompressionOneReindex_strictAboveCount_eq_of_oneLe
            (C := C) hC (show (1 : ℝ) ≤ 1 by rfl)
      _ ≤ i.succ := hCompressionCount
  let fB : Fin (m + 1) → ℝ := fun j ↦ hB.eigenvalues₀ (Fin.cast (Fintype.card_fin (m + 1)).symm j)
  have hBanti : Antitone fB := hiddenHermitianEigenvalues_antitone hB
  have hHiddenBudget :
      (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < fB j).card ≤ i.succ := by
    have hVisibleEq :
        (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < hB.eigenvalues j).card =
          (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < fB j).card := by
      rw [← finThresholdSet_ncard_eq_filterCard (P := fun j : Fin (m + 1) => (1 : ℝ) < hB.eigenvalues j)]
      rw [hermitianThresholdCount_eq_hiddenFilterCard (hM := hB) (R := fun x => (1 : ℝ) < x)]
    calc
      (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < fB j).card =
          (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < hB.eigenvalues j).card := hVisibleEq.symm
      _ ≤ i.succ := hEndpointCount
  apply not_lt.mp
  intro hgt
  have hTooMany :
      i.succ < (Finset.univ.filter fun j : Fin (m + 1) => (1 : ℝ) < fB j).card := by
    simpa [fB] using
      (Tuple.lt_card_gt_iff_apply_gt_of_antitone
        (f := fB) (a := (1 : ℝ)) (j := i.succ) hBanti).2 hgt
  exact (not_lt_of_ge hHiddenBudget) hTooMany

/-- Helper for Chapter05 Theorem 5.5.5: on the scaled owner `γ • R`, visible predecessor slots
whose reference eigenvalue is already at least `1` inherit the matching upper bound for the
interior SSVM point. -/
private lemma ssvmSelfLeftPredecessorUpper_scaledOwner
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    ∀ i : ℕ, ∀ hi : i + 1 < n,
      1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) →
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  let S : Matrix (Fin n) (Fin n) ℝ := γ • R
  have hS : S.IsHermitian := by
    -- Positive real scaling preserves Hermitian symmetry of the owner.
    have hRsymm : R.IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR
    simpa [S, Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  have hScaledCurvature :
      0 < dotProduct r (S.mulVec r) :=
    scaledSelfCurvature_pos r hγ hrRr
  let hRφ : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r hScaledCurvature.ne'
  change ∀ i : ℕ, ∀ hi : i + 1 < n,
      1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) →
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)
  intro i hi hOneLe
  cases n with
  | zero =>
      omega
  | succ m =>
      have hiFin : i < m := by
        omega
      let ii : Fin m := ⟨i, hiFin⟩
      have hSandwich :
          hRφ.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) ≤
            hB.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
        -- The SSVM interior point stays below the BFGS endpoint at the same predecessor slot.
        simpa [hRφ, hB] using
          (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature (Fin.castSucc ii)).2
      have hBUpper :
          hB.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) ≤
            hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
        -- On the left of `1`, the self-BFGS endpoint already stays below the same owner slot.
        have hScalePred :
            hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) =
              γ * hR.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
          simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ (Fin.castSucc ii)
        have hPredAtTarget :
            hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) =
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) := by
          have hCastSuccEq :
              (Fin.castSucc ii : Fin (m + 1)) = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
            apply Fin.ext
            rfl
          simpa [hCastSuccEq] using hScalePred
        simpa [hB] using
          bfgsSelfSameIndexUpper_of_oneLe hS r hrr hScaledCurvature ii
            (by simpa [hPredAtTarget] using hOneLe)
      have hScale :
          hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) =
            γ * hR.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
        -- Rewrite the scaled owner slot back to the original owner once.
        simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ (Fin.castSucc ii)
      have hCastSuccEq :
          (Fin.castSucc ii : Fin (m + 1)) = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        apply Fin.ext
        rfl
      -- Compose the SSVM/BFGS sandwich with the direct self-BFGS predecessor upper bound.
      simpa [S, hRφ, hCastSuccEq] using hSandwich.trans (hBUpper.trans_eq hScale)

/-- Helper for Chapter05 Theorem 5.5.5: in the bottom regime, the interval theorem from
Theorem 5.5.2 already forces every updated ordered eigenvalue of the scaled owner to lie above
`1`. -/
private lemma ssvmSelfBottomAll_ge_one_scaledOwner
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hLast :
      1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    ∀ i : Fin n, 1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) i) := by
  let S : Matrix (Fin n) (Fin n) ℝ := γ • R
  have hS : S.IsHermitian := by
    -- Positive real scaling preserves Hermitian symmetry of the owner.
    have hRsymm : R.IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR
    simpa [S, Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  have hScaledCurvature :
      0 < dotProduct r (S.mulVec r) :=
    scaledSelfCurvature_pos r hγ hrRr
  let hUpdate : (ssvmInverseUpdate S r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian hS r φ 1
  change ∀ j : Fin n, 1 ≤ hUpdate.eigenvalues₀ (Fin.cast (by simp) j)
  let eVisible : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let refVals : Fin (Fintype.card (Fin n)) → ℝ := fun k ↦ γ * hR.eigenvalues₀ k
  let topHidden : Fin (Fintype.card (Fin n)) := Fin.cast (by simp) ⟨0, hn⟩
  let lastHidden : Fin (Fintype.card (Fin n)) :=
    Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩
  have hnHidden : 0 < Fintype.card (Fin n) := by
    simpa using hn
  have hRefAnti : Antitone refVals := by
    intro a b hab
    -- Positive scaling preserves the hidden ordered eigenvalue ordering.
    exact mul_le_mul_of_nonneg_left (hR.eigenvalues₀_antitone hab) hγ.le
  have hLastHidden :
      1 ≤ refVals ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hnHidden (Nat.succ_pos 0)⟩ := by
    simpa [refVals] using hLast
  have hRefLower : ∀ k : Fin (Fintype.card (Fin n)), 1 ≤ refVals k := by
    -- The bottom-regime hypothesis propagates from the last hidden slot to every hidden slot.
    simpa using
      allEntries_ge_one_of_last_ge_one_of_antitone hnHidden hRefAnti hLastHidden
  have hRefUpper : ∀ k : Fin (Fintype.card (Fin n)), refVals k ≤ refVals topHidden := by
    intro k
    have hTopLe : topHidden ≤ k := by
      exact show 0 ≤ k.1 from Nat.zero_le _
    exact hRefAnti hTopLe
  have hOne : 1 ∈ Set.Icc (1 : ℝ) (refVals topHidden) := by
    exact ⟨le_rfl, hRefLower topHidden⟩
  have hBounds :
      ∀ u : Fin n, hS.eigenvalues u ∈ Set.Icc (1 : ℝ) (refVals topHidden) := by
    intro u
    let k : Fin (Fintype.card (Fin n)) := eVisible.symm u
    have hEq : hS.eigenvalues u = refVals k := by
      have hEqHidden : hS.eigenvalues₀ k = refVals k := by
        -- First prove the hidden ordered equality at the matching hidden index.
        simpa [refVals, hS, k] using
          scaledOwnerHiddenOrderedEigenvalues0_eq hR hγ k
      -- Then rewrite the visible eigenvalue through that hidden index.
      rw [eigenvalues_eq_eigenvalues0_cast hS u]
      simpa [k] using hEqHidden
    exact ⟨by simpa [hEq] using hRefLower k, by simpa [hEq] using hRefUpper k⟩
  have hVisibleAll : ∀ u : Fin n, 1 ≤ hUpdate.eigenvalues u := by
    intro u
    -- Apply the interval theorem from Theorem 5.5.2 to the scaled owner `S := γ • R`.
    simpa [S, hUpdate] using
      (ssvmInverseUpdate_self_one_eigenvalues_mem_Icc
        hS r hrr hScaledCurvature.ne'
        (show 0 < (1 : ℝ) by norm_num) hOne hBounds hφ u).1
  intro j
  let hidden : Fin (Fintype.card (Fin n)) := Fin.cast (by simp) j
  have hVisible : 1 ≤ hUpdate.eigenvalues (eVisible hidden) := hVisibleAll (eVisible hidden)
  -- Evaluate the visible theorem at the visible index corresponding to the target hidden slot.
  simpa [hUpdate, hidden, eVisible, Matrix.IsHermitian.eigenvalues] using hVisible

/-- Helper for Chapter05 Theorem 5.5.5: if a positive-definite owner successor slot is at most
`1`, then the complementary predecessor slot of the inverse owner is at least `1`. -/
private lemma inverseOwnerPred_ge_one_of_selfSucc_le_one
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSPosDef : S.PosDef) (i : Fin m)
    (hSuccLeOne :
      hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤ 1) :
    let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
    1 ≤ hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) := by
  let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
  have hSuccPos :
      0 < hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    -- Positive definiteness makes the owner successor eigenvalue invertible.
    simpa using posDefHiddenEigenvalues0_pos hSPosDef i.succ
  have hPredHidden :
      1 ≤ hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) := by
    -- Transport the `≤ 1` owner bound across the reciprocal-reverse inverse spectrum.
    rw [show hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) =
        (hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ))⁻¹ by
          simpa [hInv, finRev_castSucc_rev_eq_succ i] using
            posDefInverseEigenvalues_reciprocal_rev hSPosDef (Fin.castSucc (Fin.rev i))]
    have hInvLe :
        (1 : ℝ)⁻¹ ≤ (hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ))⁻¹ := by
      exact (inv_le_inv₀ (by norm_num : 0 < (1 : ℝ)) hSuccPos).2 hSuccLeOne
    simpa using hInvLe
  simpa [hInv] using hPredHidden

/-- Helper for Chapter05 Theorem 5.5.5: if a positive-definite owner predecessor slot is at least
`1`, then the complementary successor slot of the inverse owner is at most `1`. -/
private lemma inverseOwnerSucc_le_one_of_pred_ge_one
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSPosDef : S.PosDef) (i : Fin m)
    (hPredOneLe :
      1 ≤ hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i))) :
    let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
    hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i).succ) ≤ 1 := by
  let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
  have hPredPos :
      0 < hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- Positive definiteness makes the owner predecessor eigenvalue invertible.
    simpa using posDefHiddenEigenvalues0_pos hSPosDef (Fin.castSucc i)
  have hSuccHidden :
      hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i).succ) ≤ 1 := by
    -- Transport the `≥ 1` owner bound across the reciprocal-reverse inverse spectrum.
    rw [show hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i).succ) =
        (hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)))⁻¹ by
          simpa [hInv, finRev_revSucc_eq_castSucc i] using
            posDefInverseEigenvalues_reciprocal_rev hSPosDef ((Fin.rev i).succ)]
    have hInvLe :
        (hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)))⁻¹ ≤
          (1 : ℝ)⁻¹ := by
      exact (inv_le_inv₀ hPredPos (by norm_num : 0 < (1 : ℝ))).2 hPredOneLe
    simpa using hInvLe
  simpa [hInv] using hSuccHidden

/-- Helper for Chapter05 Theorem 5.5.5: if a positive-definite owner successor slot is at most
`1`, then the self-DFP endpoint stays above that same successor slot. -/
private lemma dfpSelfSameIndexLower_of_le_one
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSPosDef : S.PosDef) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (i : Fin m)
    (hSuccLeOne :
      hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤ 1) :
    let hD : (dfpInverseUpdate S r r).IsHermitian :=
      dfpInverseUpdate_self_isHermitian hSPosDef.isHermitian r
    hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
      hD.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
  let hD : (dfpInverseUpdate S r r).IsHermitian :=
    dfpInverseUpdate_self_isHermitian hSPosDef.isHermitian r
  have hr_ne : r ≠ 0 := by
    -- A nonzero Euclidean norm denominator forces the secant vector itself to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
  have hCurvInv : 0 < dotProduct r (S⁻¹.mulVec r) := by
    -- Positive definiteness of the inverse owner supplies the inverse-side BFGS curvature.
    simpa using hSPosDef.inv.dotProduct_mulVec_pos (by simpa using hr_ne)
  have hPredOneLe :
      1 ≤ hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) := by
    -- Normalize the owner-side `≤ 1` hypothesis to the complementary inverse predecessor slot.
    simpa [hInv] using inverseOwnerPred_ge_one_of_selfSucc_le_one hSPosDef i hSuccLeOne
  have hDPosDef : (dfpInverseUpdate S r r).PosDef := by
    -- The self-DFP endpoint stays positive definite because `dotProduct r r > 0`.
    exact
      dfpInverseUpdate_posDef_of_posDef_of_curvature
        S hSPosDef r r (dotProduct_self_pos_of_self_ne_zero hrr)
  let hDInv : (dfpInverseUpdate S r r)⁻¹.IsHermitian := hDPosDef.inv.isHermitian
  have hInvEq :
      (dfpInverseUpdate S r r)⁻¹ = bfgsInverseUpdate S⁻¹ r r := by
    -- Route correction: move DFP to the inverse side once, then rewrite the dual Hessian update
    -- to the canonical inverse-BFGS owner.
    calc
      (dfpInverseUpdate S r r)⁻¹ = dfpDualHessianUpdate S⁻¹ r r := by
        simpa using
          dfpInverseUpdate_inv_eq_dfpDualHessianUpdate
            (hH := hSPosDef) r r (dotProduct_self_pos_of_self_ne_zero hrr)
      _ = bfgsInverseUpdate S⁻¹ r r := by
        simp [dfpDualHessianUpdate_eq_bfgsInverseUpdate]
  have hInvUpper :
      hDInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) ≤
        hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) := by
    -- Apply the already-proved self-BFGS predecessor upper comparison on the inverse owner.
    simpa [hDInv, hInvEq] using
      bfgsSelfSameIndexUpper_of_oneLe hInv r hrr hCurvInv (Fin.rev i) hPredOneLe
  have hDInvRecip :
      hDInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) =
        (hD.eigenvalues₀ (Fin.cast (by simp) i.succ))⁻¹ := by
    -- The inverse DFP spectrum is the reciprocal-reverse of the direct DFP endpoint spectrum.
    simpa [hD, hDInv, finRev_castSucc_rev_eq_succ i] using
      posDefInverseEigenvalues_reciprocal_rev hDPosDef (Fin.castSucc (Fin.rev i))
  have hSInvRecip :
      hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc (Fin.rev i))) =
        (hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ))⁻¹ := by
    -- The same reciprocal-reverse formula holds for the original positive-definite owner.
    simpa [hInv, finRev_castSucc_rev_eq_succ i] using
      posDefInverseEigenvalues_reciprocal_rev hSPosDef (Fin.castSucc (Fin.rev i))
  have hDPos : 0 < hD.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    -- Positive definiteness of the self-DFP endpoint keeps its ordered eigenvalues positive.
    simpa [hD] using posDefHiddenEigenvalues0_pos hDPosDef i.succ
  have hSPos : 0 < hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    -- Positive definiteness of the owner already gives positivity of the matching slot.
    simpa using posDefHiddenEigenvalues0_pos hSPosDef i.succ
  have hHiddenLower :
      hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) i.succ) ≤
        hD.eigenvalues₀ (Fin.cast (by simp) i.succ) := by
    -- Invert the inverse-side upper bound to recover the desired direct-side lower bound.
    rw [hDInvRecip, hSInvRecip] at hInvUpper
    exact (inv_le_inv₀ hDPos hSPos).1 hInvUpper
  -- Return to the hidden-cardinality slot used by the theorem statement.
  simpa [hD] using hHiddenLower

/-- Helper for Chapter05 Theorem 5.5.5: if a positive-definite owner predecessor slot is already
at least `1`, then the self-DFP endpoint predecessor slot is also at least `1`. -/
private lemma dfpSelfPredecessor_ge_one_of_oneLe
    {m : ℕ} {S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hSPosDef : S.PosDef) (r : EuclideanSpace ℝ (Fin (m + 1)))
    (hrr : dotProduct r r ≠ 0) (i : Fin m)
    (hPredOneLe :
      1 ≤ hSPosDef.isHermitian.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i))) :
    let hD : (dfpInverseUpdate S r r).IsHermitian :=
      dfpInverseUpdate_self_isHermitian hSPosDef.isHermitian r
    1 ≤ hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
  let hD : (dfpInverseUpdate S r r).IsHermitian :=
    dfpInverseUpdate_self_isHermitian hSPosDef.isHermitian r
  have hr_ne : r ≠ 0 := by
    -- A nonzero Euclidean norm denominator forces the secant vector itself to be nonzero.
    intro hr0
    apply hrr
    simp [hr0]
  let hInv : S⁻¹.IsHermitian := hSPosDef.inv.isHermitian
  have hCurvInv : 0 < dotProduct r (S⁻¹.mulVec r) := by
    -- Positive definiteness of the inverse owner supplies the inverse-side BFGS curvature.
    simpa using hSPosDef.inv.dotProduct_mulVec_pos (by simpa using hr_ne)
  have hSuccLeOne :
      hInv.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i).succ) ≤ 1 := by
    -- Normalize the owner-side `≥ 1` predecessor bound to the complementary inverse successor.
    simpa [hInv] using inverseOwnerSucc_le_one_of_pred_ge_one hSPosDef i hPredOneLe
  have hDPosDef : (dfpInverseUpdate S r r).PosDef := by
    -- The self-DFP endpoint stays positive definite because `dotProduct r r > 0`.
    exact
      dfpInverseUpdate_posDef_of_posDef_of_curvature
        S hSPosDef r r (dotProduct_self_pos_of_self_ne_zero hrr)
  let hDInv : (dfpInverseUpdate S r r)⁻¹.IsHermitian := hDPosDef.inv.isHermitian
  have hInvEq :
      (dfpInverseUpdate S r r)⁻¹ = bfgsInverseUpdate S⁻¹ r r := by
    -- Route correction: move DFP to the inverse side once, then rewrite the dual Hessian update
    -- to the canonical inverse-BFGS owner.
    calc
      (dfpInverseUpdate S r r)⁻¹ = dfpDualHessianUpdate S⁻¹ r r := by
        simpa using
          dfpInverseUpdate_inv_eq_dfpDualHessianUpdate
            (hH := hSPosDef) r r (dotProduct_self_pos_of_self_ne_zero hrr)
      _ = bfgsInverseUpdate S⁻¹ r r := by
        simp [dfpDualHessianUpdate_eq_bfgsInverseUpdate]
  have hDInvLeOne :
      hDInv.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i).succ) ≤ 1 := by
    -- The inverse-side same-slot upper bound keeps the complementary successor slot below `1`.
    simpa [hDInv, hInvEq] using
      bfgsSelfSameIndexUpper_of_le_one hInv r hrr hCurvInv (Fin.rev i) hSuccLeOne
  have hDInvRecip :
      hDInv.eigenvalues₀ (Fin.cast (by simp) (Fin.rev i).succ) =
        (hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)))⁻¹ := by
    -- The inverse DFP spectrum is the reciprocal-reverse of the direct DFP endpoint spectrum.
    simpa [hD, hDInv, finRev_revSucc_eq_castSucc i] using
      posDefInverseEigenvalues_reciprocal_rev hDPosDef ((Fin.rev i).succ)
  have hDPos : 0 < hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- Positive definiteness of the self-DFP endpoint keeps its ordered eigenvalues positive.
    simpa [hD] using posDefHiddenEigenvalues0_pos hDPosDef (Fin.castSucc i)
  have hHiddenLower :
      1 ≤ hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)) := by
    -- Invert the inverse-side upper bound to recover the predecessor lower bound `1 ≤ λ_D,i`.
    rw [hDInvRecip] at hDInvLeOne
    have hDInvLeOne' :
        (hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc i)))⁻¹ ≤ (1 : ℝ)⁻¹ := by
      simpa using hDInvLeOne
    exact (inv_le_inv₀ hDPos (by norm_num : 0 < (1 : ℝ))).1 hDInvLeOne'
  simpa [hD] using hHiddenLower

/-- Helper for Chapter05 Theorem 5.5.5: the successor-side interlacing bounds are only needed in
the top and crossing regimes, so isolate the right-tail package in one theorem-local bridge. -/
private lemma ssvmSelfRightTailInterlacing_scaledOwner
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    (∀ hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1,
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
      (∀ (k : ℕ) (hk : k + 1 < n)
          (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
          (hCrossUpper :
            1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)),
        1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
            (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                  γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩))) := by
  -- Route correction: the right-tail package is now proved directly from the same-slot DFP lower
  -- bridge and the existing shifted BFGS upper bridge, instead of projecting the cyclic core.
  let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian
      (show (γ • R).IsHermitian by
        have hRsymm : R.IsSymm := by
          simpa [Matrix.isHermitian_iff_isSymm] using hR
        simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
      r φ 1
  let S : Matrix (Fin n) (Fin n) ℝ := γ • R
  have hS : S.IsHermitian := by
    -- Positive real scaling preserves Hermitian symmetry of the owner.
    have hRsymm : R.IsSymm := by
      simpa [Matrix.isHermitian_iff_isSymm] using hR
    simpa [S, Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ
  let hD : (dfpInverseUpdate S r r).IsHermitian := dfpInverseUpdate_self_isHermitian hS r
  let hB : (bfgsInverseUpdate S r r).IsHermitian :=
    bfgsInverseUpdate_self_isHermitian hS r (scaledSelfCurvature_pos r hγ hrRr).ne'
  have hScaledCurvature :
      0 < dotProduct r (S.mulVec r) :=
    scaledSelfCurvature_pos r hγ hrRr
  have hLastScaled :
      0 <
        hS.eigenvalues₀
          (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) := by
    -- Rewrite the visible last-slot positivity hypothesis to the scaled owner itself.
    have hScaleLast :
        hS.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) =
          γ *
            hR.eigenvalues₀
              (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) := by
      simpa [hS] using
        scaledOwnerOrderedEigenvalues0_eq hR hγ
          ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩
    exact hScaleLast.symm ▸ hScaledLastPos
  have hSPosDef : S.PosDef := by
    -- Positivity of the smallest ordered eigenvalue forces the whole scaled owner to be positive
    -- definite.
    rw [hS.posDef_iff_eigenvalues_pos]
    intro j
    let eVisible : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k : Fin (Fintype.card (Fin n)) := eVisible.symm j
    have hnHidden : 0 < Fintype.card (Fin n) := by
      simpa using hn
    have hLastHidden :
        0 < hS.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hnHidden (Nat.succ_pos 0)⟩ := by
      simpa using hLastScaled
    have hHiddenPos : 0 < hS.eigenvalues₀ k := by
      have hkLast :
          k ≤ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt hnHidden (Nat.succ_pos 0)⟩ := by
        exact show k.1 ≤ Fintype.card (Fin n) - 1 from Nat.le_pred_of_lt k.isLt
      exact lt_of_lt_of_le hLastHidden (hS.eigenvalues₀_antitone hkLast)
    rw [eigenvalues_eq_eigenvalues0_cast hS j]
    simpa [k, eVisible] using hHiddenPos
  refine ⟨?_, ?_⟩
  · intro hFirst
    refine ⟨?_, ?_⟩
    · -- The top regime already keeps every updated ordered eigenvalue at or below `1`.
      simpa [hRφ] using
        ssvmSelfTopAll_le_one_scaledOwner
          hR r hrr hrRr hn hφ hγ hScaledLastPos hFirst ⟨0, hn⟩
    · intro i hi
      cases n with
      | zero =>
          omega
      | succ m =>
          have hiFin : i < m := by
            omega
          let ii : Fin m := ⟨i, hiFin⟩
          have hSuccLeOne :
              hS.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤ 1 := by
            -- The top hypothesis propagates to every successor slot of the scaled owner.
            have hScaleTop :
                hS.eigenvalues₀ (Fin.cast (by simp) ⟨0, Nat.succ_pos m⟩) =
                  γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, Nat.succ_pos m⟩) := by
              simpa [hS] using
                scaledOwnerOrderedEigenvalues0_eq hR hγ ⟨0, Nat.succ_pos m⟩
            have hTop :
                hS.eigenvalues₀ (Fin.cast (by simp) ⟨0, Nat.succ_pos m⟩) ≤ 1 := by
              have hTopEq : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = ⟨0, hn⟩ := by
                apply Fin.ext
                rfl
              calc
                hS.eigenvalues₀ (Fin.cast (by simp) ⟨0, Nat.succ_pos m⟩) =
                    γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, Nat.succ_pos m⟩) := hScaleTop
                _ ≤ 1 := by simpa [hTopEq] using hFirst
            exact
              le_trans
                ((hiddenHermitianEigenvalues_antitone hS)
                  (by exact show (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) ≤ ii.succ from Nat.zero_le _))
                hTop
          have hLowerD :
              hS.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
                hD.eigenvalues₀ (Fin.cast (by simp) ii.succ) := by
            -- The direct self-DFP bridge upgrades the owner successor slot to the same DFP slot.
            simpa [hD] using
              dfpSelfSameIndexLower_of_le_one hSPosDef r hrr ii hSuccLeOne
          have hLowerM :
              hS.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
                hRφ.eigenvalues₀ (Fin.cast (by simp) ii.succ) := by
            have hSandwich :
                hD.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ii.succ) := by
              -- The SSVM interior point stays above the DFP endpoint at the same successor slot.
              simpa [hD, hRφ] using
                (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature ii.succ).1
            exact le_trans hLowerD hSandwich
          have hUpperB :
              hRφ.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
                hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
            have hSandwich :
                hRφ.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
                  hB.eigenvalues₀ (Fin.cast (by simp) ii.succ) := by
              -- The SSVM interior point stays below the BFGS endpoint at the same successor slot.
              simpa [hRφ, hB] using
                (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature ii.succ).2
            have hShifted :
                hB.eigenvalues₀ (Fin.cast (by simp) ii.succ) ≤
                  hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
              -- The self-BFGS endpoint already satisfies the universal shifted upper interlacing.
              simpa [hB] using
                bfgsSelfShiftedUpper_of_blockModel hS r hrr hScaledCurvature ii
            exact le_trans hSandwich hShifted
          have hScaleSucc :
              hS.eigenvalues₀ (Fin.cast (by simp) ii.succ) =
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ii.succ) := by
            -- Rewrite the scaled successor slot back to the original owner once.
            simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ ii.succ
          have hScalePred :
              hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) =
                γ * hR.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc ii)) := by
            -- Rewrite the shifted predecessor slot back to the original owner as well.
            simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ (Fin.castSucc ii)
          have hSuccEq : ii.succ = ⟨i + 1, hi⟩ := by
            apply Fin.ext
            rfl
          have hCastSuccEq :
              (Fin.castSucc ii : Fin (m + 1)) = ⟨i, Nat.lt_of_succ_lt hi⟩ := by
            apply Fin.ext
            rfl
          -- Assemble the same-slot lower and shifted upper comparisons at the target indices.
          exact ⟨by
            simpa [S, hRφ, hSuccEq] using hScaleSucc.symm.trans_le hLowerM, by
            simpa [S, hRφ, hSuccEq, hCastSuccEq] using hUpperB.trans_eq hScalePred⟩
  · intro k hk hCrossLower hCrossUpper
    cases n with
    | zero =>
        omega
    | succ m =>
        have hkFin : k < m := by
          omega
        let kk : Fin m := ⟨k, hkFin⟩
        have hSuccEq : kk.succ = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          rfl
        have hCastSuccEq :
            (Fin.castSucc kk : Fin (m + 1)) = ⟨k, Nat.lt_of_succ_lt hk⟩ := by
          apply Fin.ext
          rfl
        have hScaleSucc :
            hS.eigenvalues₀ (Fin.cast (by simp) kk.succ) =
              γ * hR.eigenvalues₀ (Fin.cast (by simp) kk.succ) := by
          -- Rewrite the crossing successor slot back to the original owner.
          simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ kk.succ
        have hScaleSuccAtCross :
            hS.eigenvalues₀ (Fin.cast (by simp) kk.succ) =
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) := by
          simpa [hSuccEq] using hScaleSucc
        have hSuccLeOne :
            hS.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤ 1 := by
          -- The crossing lower hypothesis is exactly the scaled-owner successor-slot `≤ 1` bound.
          simpa [hScaleSuccAtCross] using hCrossLower
        have hLowerD :
            hS.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤
              hD.eigenvalues₀ (Fin.cast (by simp) kk.succ) := by
          -- The direct self-DFP bridge upgrades the crossing successor slot to the same DFP slot.
          simpa [hD] using
            dfpSelfSameIndexLower_of_le_one hSPosDef r hrr kk hSuccLeOne
        have hLowerM :
            hS.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) kk.succ) := by
          have hSandwich :
              hD.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤
                hRφ.eigenvalues₀ (Fin.cast (by simp) kk.succ) := by
            -- The SSVM interior point stays above the DFP endpoint at the same crossing slot.
            simpa [hD, hRφ] using
              (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature kk.succ).1
          exact le_trans hLowerD hSandwich
        have hBottomCross :
            hRφ.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤ 1 := by
          have hSandwich :
              hRφ.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤
                hB.eigenvalues₀ (Fin.cast (by simp) kk.succ) := by
            -- The SSVM interior point stays below the BFGS endpoint at the same crossing slot.
            simpa [hRφ, hB] using
              (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature kk.succ).2
          have hUpperB :
              hB.eigenvalues₀ (Fin.cast (by simp) kk.succ) ≤ 1 := by
            -- The self-BFGS endpoint already keeps the crossing successor slot below `1`.
            simpa [hB] using
              bfgsSelfSameIndexUpper_of_le_one hS r hrr hScaledCurvature kk hSuccLeOne
          exact le_trans hSandwich hUpperB
        have hTopCross :
            1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) := by
          have hScalePred :
              hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) =
                γ * hR.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) := by
            -- Rewrite the crossing predecessor slot back to the original owner as well.
            simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ (Fin.castSucc kk)
          have hScalePredAtCross :
              hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) =
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) := by
            simpa [hCastSuccEq] using hScalePred
          have hPredOneLe :
              1 ≤ hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) := by
            -- Rewrite the crossing predecessor lower hypothesis to the scaled-owner slot itself.
            simpa [hScalePredAtCross] using hCrossUpper
          have hPredDGeOne :
              1 ≤ hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) := by
            -- The direct predecessor-side self-DFP bridge keeps the DFP predecessor slot above `1`.
            simpa [hD] using
              dfpSelfPredecessor_ge_one_of_oneLe hSPosDef r hrr kk hPredOneLe
          have hPredLowerM :
              1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) := by
            have hSandwich :
                hD.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) ≤
                  hRφ.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc kk)) := by
              -- The SSVM interior point stays above the DFP endpoint at the same predecessor slot.
              simpa [hD, hRφ] using
                (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature
                  (Fin.castSucc kk)).1
            exact le_trans hPredDGeOne hSandwich
          -- Route correction: close the crossing predecessor lower bound by the direct spectral
          -- chain `1 ≤ λ_S(k) ≤ λ_D(k) ≤ μ_k`, not by locating an eigenvalue-`1` witness.
          exact hPredLowerM
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [kk] using hTopCross
        · simpa [S, hRφ, kk] using hScaleSucc.symm.trans_le hLowerM
        · simpa [kk] using hBottomCross
        · intro j hj_lower hj_upper
          have hjFin : j < m := by
            omega
          let jj : Fin m := ⟨j, hjFin⟩
          have hTailLeOne :
              hS.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤ 1 := by
            -- Antitonicity carries the crossing successor upper bound to the whole right tail.
            have hStepLe : (kk.succ : Fin (m + 1)) ≤ jj.succ := by
              show k + 1 ≤ j + 1
              exact le_trans hj_lower (Nat.le_succ j)
            exact le_trans ((hiddenHermitianEigenvalues_antitone hS) hStepLe) hSuccLeOne
          have hLowerDtail :
              hS.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤
                hD.eigenvalues₀ (Fin.cast (by simp) jj.succ) := by
            -- Apply the same direct DFP bridge at each successor slot on the right tail.
            simpa [hD] using
              dfpSelfSameIndexLower_of_le_one hSPosDef r hrr jj hTailLeOne
          have hLowerMtail :
              hS.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤
                hRφ.eigenvalues₀ (Fin.cast (by simp) jj.succ) := by
            have hSandwich :
                hD.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤
                  hRφ.eigenvalues₀ (Fin.cast (by simp) jj.succ) := by
              -- The same SSVM/DFP sandwich applies uniformly on the right tail.
              simpa [hD, hRφ] using
                (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature jj.succ).1
            exact le_trans hLowerDtail hSandwich
          have hUpperBtail :
              hRφ.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤
                hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc jj)) := by
            have hSandwich :
                hRφ.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤
                  hB.eigenvalues₀ (Fin.cast (by simp) jj.succ) := by
              -- The SSVM interior point also stays below the BFGS endpoint on the whole tail.
              simpa [hRφ, hB] using
                (ssvmSelfEigenvalueSandwich_scaledOwner hS r hφ hScaledCurvature jj.succ).2
            have hShifted :
                hB.eigenvalues₀ (Fin.cast (by simp) jj.succ) ≤
                  hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc jj)) := by
              -- The universal shifted BFGS upper comparison remains uniform on the right tail.
              simpa [hB] using
                bfgsSelfShiftedUpper_of_blockModel hS r hrr hScaledCurvature jj
            exact le_trans hSandwich hShifted
          have hScaleSucc :
              hS.eigenvalues₀ (Fin.cast (by simp) jj.succ) =
                γ * hR.eigenvalues₀ (Fin.cast (by simp) jj.succ) := by
            -- Rewrite the current successor slot back to the original owner once.
            simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ jj.succ
          have hScalePred :
              hS.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc jj)) =
                γ * hR.eigenvalues₀ (Fin.cast (by simp) (Fin.castSucc jj)) := by
            -- Rewrite the corresponding predecessor slot back to the original owner as well.
            simpa [hS] using scaledOwnerOrderedEigenvalues0_eq hR hγ (Fin.castSucc jj)
          have hSuccEq : jj.succ = ⟨j + 1, hj_upper⟩ := by
            apply Fin.ext
            rfl
          have hCastSuccEq :
              (Fin.castSucc jj : Fin (m + 1)) = ⟨j, Nat.lt_of_succ_lt hj_upper⟩ := by
            apply Fin.ext
            rfl
          exact ⟨by
            simpa [S, hRφ, hSuccEq] using hScaleSucc.symm.trans_le hLowerMtail, by
            simpa [S, hRφ, hSuccEq, hCastSuccEq] using hUpperBtail.trans_eq hScalePred⟩

/-- Helper for Chapter05 Theorem 5.5.5: on slots where the owner eigenvalue is still at least
`1`, the self-BFGS endpoint stays below the same visible predecessor slot, and the direct
right-tail package is now proved independently. -/
private lemma ssvmSelfScaledOwnerVisibleComparisonCore
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    (∀ i : ℕ, ∀ hi : i + 1 < n,
      1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) →
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
      (∀ hScaledLastPos :
          0 <
            γ *
              hR.eigenvalues₀
                (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩),
        ((∀ hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1,
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1 ∧
          ∀ i : ℕ, ∀ hi : i + 1 < n,
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
                hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
        (∀ (k : ℕ) (hk : k + 1 < n)
            (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
            (hCrossUpper :
              1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)),
          1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
              (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩))))) := by
  -- Route correction: once the right-tail bridge is direct, the common core is only the product
  -- of the already-stable left package and the rewritten right package.
  let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian
      (show (γ • R).IsHermitian by
        have hRsymm : R.IsSymm := by
          simpa [Matrix.isHermitian_iff_isSymm] using hR
        simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
      r φ 1
  refine ⟨?_, ?_⟩
  · simpa [hRφ] using
      ssvmSelfLeftPredecessorUpper_scaledOwner hR r hrr hrRr hn hφ hγ
  · intro hScaledLastPos
    simpa [hRφ] using
      ssvmSelfRightTailInterlacing_scaledOwner
        hR r hrr hrRr hn hφ hγ hScaledLastPos

/-- Combine the three ordered-eigenvalue conclusions for the self-scaled inverse update. -/
private lemma ssvmInverseUpdateSelfScaledOwnerOrderedCases
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian
        (show (γ • R).IsHermitian by
          have hRsymm : R.IsSymm := by
            simpa [Matrix.isHermitian_iff_isSymm] using hR
          simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
        r φ 1
    (∀ hLast :
        1 ≤
          γ *
            hR.eigenvalues₀
              (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩),
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) = 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
    (∀ hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1,
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) = 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ 1) ∧
    (∀ (hLast :
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) ≤
            1)
        (hFirst : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩)) (k : ℕ)
        (hk : k + 1 < n)
        (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
        (hCrossUpper :
          1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)),
      (∀ j : ℕ, ∀ hj : j + 1 < k + 1,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, Nat.lt_trans hj hk⟩) ≤
            hRφ.eigenvalues₀
              (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ∧
          hRφ.eigenvalues₀
              (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩))
        ∧ 1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
                (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                  γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                      γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩))
                  ∧ (hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) = 1 ∨
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) = 1)) := by
  -- Route correction: once the scaled-owner visible interlacing package is isolated, the three
  -- public branches reduce to the existing order-theoretic insertion combinators.
  let hRφ : (ssvmInverseUpdate (γ • R) r r φ 1).IsHermitian :=
    ssvmInverseUpdate_self_isHermitian
      (show (γ • R).IsHermitian by
        have hRsymm : R.IsSymm := by
          simpa [Matrix.isHermitian_iff_isSymm] using hR
        simpa [Matrix.isHermitian_iff_isSymm] using hRsymm.smul γ)
      r φ 1
  let refVals : Fin n → ℝ := fun i ↦ γ * hR.eigenvalues₀ (Fin.cast (by simp) i)
  let μ : Fin n → ℝ := fun i ↦ hRφ.eigenvalues₀ (Fin.cast (by simp) i)
  have hLowerWitness :
      (∃ t : Fin (Fintype.card (Fin n)), hRφ.eigenvalues₀ t = 1) ∧
        (∀ i : ℕ, ∀ hi : i + 1 < n,
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) := by
    -- Import the already verified witness of eigenvalue `1` together with the left lower family.
    simpa [hRφ] using
      ssvmSelfVisibleLowerWitness_scaledOwner hR r hrr hrRr hn hφ hγ
  have hLeftUpper :
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) →
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    -- The predecessor upper comparison is only valid on the left of the inserted eigenvalue `1`.
    simpa [hRφ] using
      ssvmSelfLeftPredecessorUpper_scaledOwner hR r hrr hrRr hn hφ hγ
  have hRightTail :
      (∀ hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1,
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1 ∧
          ∀ i : ℕ, ∀ hi : i + 1 < n,
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
                hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
        (∀ (k : ℕ) (hk : k + 1 < n)
            (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
            (hCrossUpper :
              1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)),
          1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
              (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩))) := by
    -- Only the top/crossing right-tail bridge remains outside the left-of-`1` package.
    simpa [hRφ] using
      ssvmSelfRightTailInterlacing_scaledOwner hR r hrr hrRr hn hφ hγ hScaledLastPos
  have hRefAnti : Antitone refVals := by
    intro a b hab
    -- Positive scaling preserves the antitonicity of the ordered reference spectrum.
    exact mul_le_mul_of_nonneg_left
      (hR.eigenvalues₀_antitone (by simpa using hab)) hγ.le
  have hμAnti : Antitone μ := by
    intro a b hab
    -- The updated Hermitian owner already supplies an antitone ordered eigenvalue list.
    simpa [μ] using hRφ.eigenvalues₀_antitone (by simpa using hab)
  have hOne : ∃ t : Fin n, μ t = 1 := by
    rcases hLowerWitness.1 with ⟨t, ht⟩
    -- Transport the hidden-cardinality witness back to the visible `Fin n` indexing.
    refine ⟨Fin.cast (Fintype.card_fin n) t, ?_⟩
    simpa [μ] using ht
  have hVisiblePrev :
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        refVals ⟨i + 1, hi⟩ ≤ μ ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
          (1 ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩ →
            μ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · -- Normalize the predecessor-slot lower family to the local `refVals` and `μ` owners.
      simpa [refVals, μ] using hLowerWitness.2 i hi
    · intro hOneLe
      -- Normalize the left-of-`1` predecessor upper bridge to the local `refVals` and `μ` owners.
      simpa [refVals, μ] using hLeftUpper i hi hOneLe
  refine ⟨?_, ?_, ?_⟩
  · intro hLast
    have hμLower : ∀ i : Fin n, 1 ≤ μ i := by
      -- The bottom regime is exactly the interval theorem from Theorem 5.5.2.
      simpa [μ] using
        ssvmSelfBottomAll_ge_one_scaledOwner hR r hrr hrRr hn hφ hγ
          (by simpa [refVals] using hLast)
    have hRefLower : ∀ i : Fin n, 1 ≤ refVals i := by
      -- In the bottom regime every reference slot lies on the left of the inserted eigenvalue `1`.
      simpa using allEntries_ge_one_of_last_ge_one_of_antitone hn hRefAnti
        (by simpa [refVals] using hLast)
    have hVisiblePrevBottom :
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          refVals ⟨i + 1, hi⟩ ≤ μ ⟨i, Nat.lt_of_succ_lt hi⟩ ∧
            μ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      intro i hi
      exact ⟨(hVisiblePrev i hi).1, (hVisiblePrev i hi).2 (hRefLower ⟨i, Nat.lt_of_succ_lt hi⟩)⟩
    -- The bottom-endpoint branch is now the pure insertion lemma.
    simpa [refVals, μ] using
      bottomInsertionCase_of_interlacing
        hn hRefAnti hμAnti
        (by simpa [refVals] using hLast) hμLower hOne hVisiblePrevBottom
  · intro hFirst
    have hRefUpper : ∀ i : Fin n, refVals i ≤ 1 := by
      -- The reference spectrum stays below `1` once its first entry does.
      simpa [refVals] using
        allEntries_le_one_of_first_le_one_of_antitone hn hRefAnti
          (by simpa [refVals] using hFirst)
    have hVisibleNextTop :
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          refVals ⟨i + 1, hi⟩ ≤ μ ⟨i + 1, hi⟩ ∧
            μ ⟨i + 1, hi⟩ ≤ refVals ⟨i, Nat.lt_of_succ_lt hi⟩ := by
      intro i hi
      -- In the top regime, the right-tail bridge supplies the full successor-slot interlacing.
      simpa [refVals, μ] using (hRightTail.1 hFirst).2 i hi
    have hFirstUpper : μ ⟨0, hn⟩ ≤ 1 := by
      by_cases hOneDim : n = 1
      · subst hOneDim
        rcases hOne with ⟨t, ht⟩
        have htZero : t = ⟨0, Nat.succ_pos 0⟩ := by
          apply Fin.ext
          omega
        subst htZero
        simpa [μ] using ht.le
      · exact (hRightTail.1 hFirst).1
    have hμUpper : ∀ i : Fin n, μ i ≤ 1 := by
      -- Once the first updated slot is at most `1`, antitonicity propagates the upper bound.
      simpa using allEntries_le_one_of_first_le_one_of_antitone hn hμAnti hFirstUpper
    -- The top-endpoint branch is now the pure insertion lemma.
    simpa [refVals, μ] using
      topInsertionCase_of_interlacing
        hn hRefAnti hμAnti
        (by simpa [refVals] using hFirst) hμUpper hOne hVisibleNextTop
  · intro hLast hFirst k hk hCrossLower hCrossUpper
    have hCrossTail := hRightTail.2 k hk hCrossLower hCrossUpper
    have hTopCross : 1 ≤ μ ⟨k, Nat.lt_of_succ_lt hk⟩ := by
      -- The crossing-slot lower bound is part of the case-sensitive right-tail bridge.
      simpa [μ] using hCrossTail.1
    have hCrossLowerAtSucc :
        refVals ⟨k + 1, hk⟩ ≤ μ ⟨k + 1, hk⟩ := by
      -- The first successor-slot lower bound in the crossing regime comes from the same bridge.
      simpa [refVals, μ] using hCrossTail.2.1
    have hBottomCross : μ ⟨k + 1, hk⟩ ≤ 1 := by
      exact hCrossTail.2.2.1
    have hRight :
        ∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
          refVals ⟨j + 1, hj_upper⟩ ≤ μ ⟨j + 1, hj_upper⟩ ∧
            μ ⟨j + 1, hj_upper⟩ ≤ refVals ⟨j, Nat.lt_of_succ_lt hj_upper⟩ := by
      intro j hj_lower hj_upper
      -- On the right tail, the same bridge already gives the full successor-slot interlacing.
      simpa [refVals, μ] using hCrossTail.2.2.2 j hj_lower hj_upper
    -- The crossing branch is also a direct application of the abstract insertion lemma.
    simpa [refVals, μ] using
      crossingInsertionCase_of_interlacing
        hμAnti k hk
        (fun j hj ↦
          ⟨(hVisiblePrev j (Nat.lt_trans hj hk)).1,
            (hVisiblePrev j (Nat.lt_trans hj hk)).2 <|
              by
                have hj_le : j ≤ k := by
                  omega
                exact le_trans hCrossUpper (hRefAnti (by simpa using hj_le))⟩)
        hTopCross
        ((hVisiblePrev k hk).2 hCrossUpper)
        hCrossLowerAtSucc
        hBottomCross
        hRight
        hOne

/-- Helper for Chapter05 Theorem 5.5.5: package the three ordered-eigenvalue conclusions into one
theorem-local frontier so the remaining blocker is a single ordered interlacing argument rather
than three duplicated case statements. -/
private lemma ssvmInverseUpdateSelfEigenvaluesOrderedCases
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    (∀ hLast :
        1 ≤
          γ *
            hR.eigenvalues₀
              (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩),
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) = 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
    (∀ hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1,
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) = 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ 1) ∧
    (∀ (hLast :
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) ≤
            1)
        (hFirst : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩)) (k : ℕ)
        (hk : k + 1 < n)
        (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
        (hCrossUpper :
          1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)),
      (∀ j : ℕ, ∀ hj : j + 1 < k + 1,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, Nat.lt_trans hj hk⟩) ≤
            hRφ.eigenvalues₀
              (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ∧
          hRφ.eigenvalues₀
              (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩))
        ∧ 1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
                (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                  γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                      γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩))
                  ∧ (hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) = 1 ∨
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) = 1)) := by
  -- Rewrite the target update to the `γ = 1` update of the scaled owner `γ • R`.
  simpa [ssvmInverseUpdate_self_one_eq_self_scaled r φ γ] using
    ssvmInverseUpdateSelfScaledOwnerOrderedCases hR r hrr hrRr hn hφ hγ hScaledLastPos

/-- Theorem 5 5 5: package the three ordered-eigenvalue conclusions on the canonical
self-scaling SSVM owner into one main theorem, from which the three public case statements are
obtained by projection. -/
theorem ssvmInverseUpdate_self_eigenvalues_ordered
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    (∀ hLast :
        1 ≤
          γ *
            hR.eigenvalues₀
              (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩),
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) = 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩)) ∧
    (∀ hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1,
      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) = 1 ∧
        ∀ i : ℕ, ∀ hi : i + 1 < n,
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ 1) ∧
    (∀ (hLast :
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) ≤
            1)
        (hFirst : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩)) (k : ℕ)
        (hk : k + 1 < n) (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
        (hCrossUpper :
          1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)),
      (∀ j : ℕ, ∀ hj : j + 1 < k + 1,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, Nat.lt_trans hj hk⟩) ≤
            hRφ.eigenvalues₀
              (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ∧
          hRφ.eigenvalues₀
              (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩))
        ∧ 1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
                (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                  γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                      hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                      γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩))
                  ∧ (hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) = 1 ∨
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) = 1)) := by
  -- Route correction: the public theorem is now only the transport/projection wrapper around the
  -- theorem-local packaged proof on the same owner.
  simpa using
    ssvmInverseUpdateSelfEigenvaluesOrderedCases hR r hrr hrRr hn hφ hγ hScaledLastPos

/-- sun_yuan_otm_ch05_theorem_5_5_5_0279 (1): Chapter05 Theorem 5.5.5: if
`φ ∈ Set.Icc (0 : ℝ) 1`, `0 < γ`, the SSVM denominators `dotProduct r r` and
`dotProduct r (R.mulVec r)` are valid with `0 < dotProduct r (R.mulVec r)`, and the smallest
eigenvalue of `γ • R` is at least `1`, then the smallest eigenvalue of the self-scaling SSVM
representative update is `1`, and each remaining updated eigenvalue lies between consecutive
eigenvalues of `γ • R`. -/
theorem ssvmInverseUpdate_self_eigenvalues_case_ge_one
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hLast :
      1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩)) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) = 1 ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) := by
  have hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) :=
    lt_of_lt_of_le zero_lt_one hLast
  -- Project the first component of the packaged ordered-eigenvalue theorem.
  simpa using
    (ssvmInverseUpdate_self_eigenvalues_ordered
      hR r hrr hrRr hn hφ hγ hScaledLastPos).1 hLast

/-- sun_yuan_otm_ch05_theorem_5_5_5_0279 (2): Chapter05 Theorem 5.5.5: if `φ ∈ Set.Icc
(0 : ℝ) 1`, `0 < γ`, the SSVM
denominators `dotProduct r r` and `dotProduct r (R.mulVec r)` are valid with
`0 < dotProduct r (R.mulVec r)`, the smallest eigenvalue of `γ • R` is positive, and the largest
eigenvalue of `γ • R` is at most `1`, then the largest eigenvalue of the self-scaling SSVM
representative update is `1`, and each remaining updated eigenvalue lies between consecutive
eigenvalues of `γ • R`. -/
theorem ssvmInverseUpdate_self_eigenvalues_case_le_one
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩))
    (hFirst : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) ≤ 1) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩) = 1 ∧
      ∀ i : ℕ, ∀ hi : i + 1 < n,
        γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ∧
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨i + 1, hi⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ∧
              γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨i, Nat.lt_of_succ_lt hi⟩) ≤ 1 := by
  -- Project the second component of the packaged ordered-eigenvalue theorem.
  simpa using
    (ssvmInverseUpdate_self_eigenvalues_ordered
      hR r hrr hrRr hn hφ hγ hScaledLastPos).2.1 hFirst

/-- sun_yuan_otm_ch05_theorem_5_5_5_0279 (3): Chapter05 Theorem 5.5.5: if `φ ∈ Set.Icc
(0 : ℝ) 1`, `0 < γ`, the SSVM
denominators `dotProduct r r` and `dotProduct r (R.mulVec r)` are valid with
`0 < dotProduct r (R.mulVec r)`, the smallest eigenvalue of `γ • R` is positive,
`γ * λₙ ≤ 1 ≤ γ * λ₁`, and the zero-based crossing index `k` (representing the textbook index
`i₀ = k + 1`) satisfies
`γ * λ_(k + 2) ≤ 1 ≤ γ * λ_(k + 1)`, then the updated eigenvalues interlace with the scaled
eigenvalues on the left side of that crossing, with `μ_(k + 1)` and `μ_(k + 2)` straddling `1`,
the scaled eigenvalue tail continuing on the right down to `γ * λₙ`, and one of those two
updated eigenvalues equal to `1`. -/
theorem ssvmInverseUpdate_self_eigenvalues_case_crossing_one
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian) (r : EuclideanSpace ℝ (Fin n))
    (hrr : dotProduct r r ≠ 0) (hrRr : 0 < dotProduct r (R.mulVec r)) {φ γ : ℝ}
    (hn : 0 < n) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 < γ)
    (hScaledLastPos :
      0 <
        γ *
          hR.eigenvalues₀
            (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩))
    (hLast :
      γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨n - 1, Nat.sub_lt hn (Nat.succ_pos 0)⟩) ≤ 1)
    (hFirst : 1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨0, hn⟩))
    (k : ℕ) (hk : k + 1 < n)
    (hCrossLower : γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1)
    (hCrossUpper :
      1 ≤ γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    let hRφ : (ssvmInverseUpdate R r r φ γ).IsHermitian :=
      ssvmInverseUpdate_self_isHermitian hR r φ γ
    (∀ j : ℕ, ∀ hj : j + 1 < k + 1,
      γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, Nat.lt_trans hj hk⟩) ≤
          hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ∧
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩) ≤
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt (Nat.lt_trans hj hk)⟩)) ∧
      1 ≤ hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
        hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
            γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) ∧
          γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤
              hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ∧
            hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) ≤ 1 ∧
              (∀ j : ℕ, ∀ hj_lower : k + 1 ≤ j, ∀ hj_upper : j + 1 < n,
                γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ∧
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨j + 1, hj_upper⟩) ≤
                    γ * hR.eigenvalues₀ (Fin.cast (by simp) ⟨j, Nat.lt_of_succ_lt hj_upper⟩)) ∧
                (hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k, Nat.lt_of_succ_lt hk⟩) = 1 ∨
                  hRφ.eigenvalues₀ (Fin.cast (by simp) ⟨k + 1, hk⟩) = 1) := by
  -- Project the crossing component of the packaged ordered-eigenvalue theorem.
  simpa using
    (ssvmInverseUpdate_self_eigenvalues_ordered
      hR r hrr hrRr hn hφ hγ hScaledLastPos).2.2
      hLast hFirst k hk hCrossLower hCrossUpper

end
