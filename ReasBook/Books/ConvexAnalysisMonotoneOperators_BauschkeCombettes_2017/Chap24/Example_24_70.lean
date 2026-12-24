/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_38
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_68

open Matrix
open scoped BigOperators

noncomputable section

namespace Matrix

/-- Helper definition: the Schatten `p`-norm written as the `ℓ^p` expression over the full
singular-value index set `Fin (min M N)`. -/
def schattenNorm {M N : ℕ} (p : ℝ) (A : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  (∑ i : Fin (min M N), A.singularValues i.1 ^ p) ^ (1 / p)

/- Example 24.70: the textbook Schatten `p`-norm is written `‖A‖_Sch[p]`. -/
notation "‖" A "‖_Sch[" p "]" => schattenNorm p A

/-- Helper for Example 24.70: only the singular values with index below the rank contribute to the
power sum. -/
private theorem sum_singularValues_rpow_eq_sum_range_rank
    {M N : ℕ} (p : ℝ) (hp : 1 < p) (A : Matrix (Fin M) (Fin N) ℝ) :
    ∑ i : Fin (min M N), A.singularValues i.1 ^ p =
      ∑ i ∈ Finset.range A.rank, A.singularValues i ^ p := by
  rw [← Finset.sum_range fun i ↦ A.singularValues i ^ p]
  refine (Finset.sum_subset (Finset.range_subset_range.2
    (le_min (Matrix.rank_le_height A) (Matrix.rank_le_width A))) fun i _ hi ↦ ?_).symm
  rw [(Matrix.singularValues_eq_zero_iff_rank_le A).2
    (not_lt.1 fun h ↦ hi (Finset.mem_range.2 h)), Real.zero_rpow (by linarith)]

/-- Example 24.70: if `p ∈ ]1,+∞[`, then the Schatten `p`-norm of a real rectangular matrix `A`
is the `ℓ^p` norm of the nonzero singular values,
`(∑ i in Finset.range A.rank, A.singularValues i ^ p) ^ (1 / p)`. -/
theorem schattenNorm_eq_sum_range_rank_singularValues
    {M N : ℕ} (p : ℝ) (hp : 1 < p) (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖A‖_Sch[p] =
      (Finset.sum (Finset.range A.rank) fun i ↦ A.singularValues i ^ p) ^ (1 / p) := by
  rw [schattenNorm, sum_singularValues_rpow_eq_sum_range_rank p hp A]

end Matrix

namespace ERealFunction

/-- The Example 24.70 Schatten-power penalty `A ↦ γ * ‖A‖_Sch[p]^p`, packaged through
the rectangular singular-value penalty owner from Proposition 24.68 specialized to
`φ = γ • absPowerFunction p`. -/
abbrev schattenPowerPenalty {M N : ℕ} (p : ℝ) (γ : PosReal) :
    RectangularMatrixSpace M N → Set.Ioi (⊥ : EReal) :=
  rectangularMatrixSingularValuePenalty (γ • absPowerFunction p)

/-- The scalar power model `η ↦ |η|^p`, viewed as an `EReal`-valued owner, is even. -/
theorem absPowerFunction_even (p : ℝ) :
    Function.Even (absPowerFunction p) := by
  intro ξ
  apply Subtype.ext
  simp [absPowerFunction, abs_neg]

/-- Positive scaling preserves the evenness of the scalar power model `η ↦ |η|^p`. -/
theorem smul_absPowerFunction_even (p : ℝ) (γ : PosReal) :
    Function.Even (γ • absPowerFunction p) := by
  intro ξ
  apply Subtype.ext
  simp [abs_neg]

/-- The source diagonal matrix whose first `A.rank` diagonal entries are the scalar proximal
points from Example 24.38 applied to the singular values of `A`, and whose remaining diagonal
entries are `0`. -/
abbrev proxSchattenPowerSingularValueDiagonal {M N : ℕ}
    (p : ℝ) (hp : 1 < p) (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  proxSingularValueDiagonal (γ • absPowerFunction p)
    (smul_mem_gammaZero (absPowerFunction p) (absPowerFunction_mem_gammaZero p hp) γ) A

/-- The matrix `U * proxSchattenPowerSingularValueDiagonal p hp γ A * Vᵀ` attached to a chosen
singular value decomposition of `A`. -/
abbrev proxSchattenPowerSvdRecomposition {M N : ℕ}
    (p : ℝ) (hp : 1 < p) (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  proxSvdRecomposition (γ • absPowerFunction p)
    (smul_mem_gammaZero (absPowerFunction p) (absPowerFunction_mem_gammaZero p hp) γ) A U V

/-- Helper for Example 24.70: the Schatten-power penalty as a sum over all singular values. -/
private theorem schattenPowerPenalty_apply_eq_smul_sum
    {M N : ℕ} (p : ℝ) (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ) :
    (schattenPowerPenalty p γ (matrixToEuclidean A) : EReal) =
      (((γ : ℝ) * ∑ i : Fin (min M N), A.singularValues i.1 ^ p) : ℝ) := by
  rw [schattenPowerPenalty, rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply,
    Finset.mul_sum, coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posReal_smul_apply, absPowerFunction_apply,
    abs_of_nonneg (Matrix.singularValues_nonneg A i.1), ← EReal.coe_mul]

/-- Evaluating `schattenPowerPenalty p γ` at a matrix gives the source penalty
`γ * ‖A‖_Sch[p]^p`. -/
theorem schattenPowerPenalty_apply_eq_smul_schattenNorm
    {M N : ℕ} (p : ℝ) (hp : 1 < p) (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ) :
    (schattenPowerPenalty p γ (matrixToEuclidean A) : EReal) =
      (((γ : ℝ) * ‖A‖_Sch[p] ^ p) : ℝ) := by
  have hsum : 0 ≤ ∑ i : Fin (min M N), A.singularValues i.1 ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (Matrix.singularValues_nonneg A i.1) p
  rw [schattenPowerPenalty_apply_eq_smul_sum, schattenNorm, ← Real.rpow_mul hsum,
    one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]

/-- Evaluating `schattenPowerPenalty p γ` at a matrix gives the source sum
`γ * ∑_{i < rank A} σᵢ(A)^p`. -/
theorem schattenPowerPenalty_apply_eq_smul_sum_range_rank_singularValues
    {M N : ℕ} (p : ℝ) (hp : 1 < p) (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ) :
    (schattenPowerPenalty p γ (matrixToEuclidean A) : EReal) =
      (((γ : ℝ) *
          Finset.sum (Finset.range A.rank) fun i ↦ A.singularValues i ^ p) : ℝ) := by
  rw [schattenPowerPenalty_apply_eq_smul_sum,
    Matrix.sum_singularValues_rpow_eq_sum_range_rank p hp A]

/-- Bridge view: under the dimension hypothesis required by Proposition 24.68, the Schatten-power
penalty `A ↦ γ * ‖A‖_Sch[p]^p` belongs to `Γ₀(RectangularMatrixSpace M N)`. -/
theorem schattenPowerPenalty_mem_gammaZero
    {M N : ℕ} (hm : 2 ≤ min M N) (p : ℝ) (hp : 1 < p) (γ : PosReal) :
    schattenPowerPenalty p γ ∈ Γ₀(RectangularMatrixSpace M N) := by
  simpa [schattenPowerPenalty] using
    rectangularMatrixSingularValuePenalty_mem_gammaZero hm
      (γ • absPowerFunction p)
      (smul_mem_gammaZero (absPowerFunction p) (absPowerFunction_mem_gammaZero p hp) γ)
      (smul_absPowerFunction_even p γ)

/-- Applying Proposition 24.68 with `φ = γ • absPowerFunction p` yields the proximal
point of the Schatten-power penalty by conjugating the diagonal matrix of scalar
proximal points of the singular values. -/
theorem prox_schattenPowerPenalty_eq_orthogonal_conj_proxSingularValueDiagonal
    {M N : ℕ} (hm : 2 ≤ min M N) (p : ℝ) (hp : 1 < p) (γ : PosReal)
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ)
    (hsvd : A = svdRecomposition A U V) :
    Prox[schattenPowerPenalty p γ,
      schattenPowerPenalty_mem_gammaZero hm p hp γ] (matrixToEuclidean A) =
      matrixToEuclidean
        (proxSchattenPowerSvdRecomposition p hp γ A U V) := by
  simpa [schattenPowerPenalty, proxSchattenPowerSvdRecomposition] using
    prox_rectangularMatrixSingularValuePenalty_matrixToEuclidean hm
      (γ • absPowerFunction p)
      (smul_mem_gammaZero (absPowerFunction p) (absPowerFunction_mem_gammaZero p hp) γ)
      (smul_absPowerFunction_even p γ)
      A U V hsvd

end ERealFunction
