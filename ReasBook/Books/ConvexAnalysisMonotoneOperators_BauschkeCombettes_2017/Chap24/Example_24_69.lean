/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.Definition_12_16
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ScaledProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_68

open ERealFunction
open Matrix
open scoped BigOperators InnerProductSpace

noncomputable section

namespace Matrix

/-- The nuclear norm of a real rectangular matrix, written as the full singular-value sum. -/
def nuclearNorm {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) : ℝ :=
  ∑ i : Fin (min M N), A.singularValues i.1

/- Example 24.69: the textbook nuclear norm is written `‖A‖_*`. -/
notation "‖" A "‖_*" => nuclearNorm A

/-- Example 24.69 (1): for a real `M × N` matrix, the nuclear norm is the sum of the first
`A.rank` singular values, which is the zero-indexed form of `(24.137)`. -/
theorem nuclearNorm_eq_sum_range_rank_singularValues
    {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    ‖A‖_* = Finset.sum (Finset.range A.rank) (fun i ↦ A.singularValues i) := by
  rw [nuclearNorm, ← Finset.sum_range fun i ↦ A.singularValues i]
  -- The singular values with index at least `A.rank` vanish.
  refine (Finset.sum_subset (Finset.range_subset_range.2
    (le_min (Matrix.rank_le_height A) (Matrix.rank_le_width A))) fun i _ hi ↦ ?_).symm
  exact (Matrix.singularValues_eq_zero_iff_rank_le A).2
    (not_lt.1 fun h ↦ hi (Finset.mem_range.2 h))

/-- The source matrix `Σ_nuc` from `(24.138)`, obtained by soft-thresholding the nonzero singular
values of `A` at the level `γ`. -/
abbrev nuclearSoftThresholdDiagonal {M N : ℕ}
    (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  proxSingularValueDiagonal
    (γ • scaledNormKernel 1)
    (smul_mem_gammaZero
      (scaledNormKernel 1)
      (scaledNormKernel_mem_gammaZero 1)
      γ)
    A

/-- Helper for Example 24.69: at a nonnegative point, the proximity operator of `γ |·|` is the soft
threshold `max (x - γ) 0`. -/
private theorem prox_smul_scaledNormKernel_one_of_nonneg (γ : PosReal) {x : ℝ} (hx : 0 ≤ x) :
    Prox[γ • scaledNormKernel 1, smul_mem_gammaZero (scaledNormKernel 1)
      (scaledNormKernel_mem_gammaZero 1) γ] x = max (x - (γ : ℝ)) 0 := by
  have hγ : 0 < (γ : ℝ) := γ.2
  have hvalue : ∀ y : ℝ, ((γ • scaledNormKernel 1 : ℝ → Set.Ioi (⊥ : EReal)) y : EReal) =
      (((γ : ℝ) * |y| : ℝ) : EReal) := fun y ↦ by
    rw [posReal_smul_apply, scaledNormKernel_apply, ← EReal.coe_mul]
    simp
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential
    (hf := smul_mem_gammaZero (scaledNormKernel 1) (scaledNormKernel_mem_gammaZero 1) γ)
    (x := x) (p := max (x - (γ : ℝ)) 0)).2 ?_
  rw [mem_subdifferential_iff]
  intro y
  change ((⟪y - max (x - (γ : ℝ)) 0, x - max (x - (γ : ℝ)) 0⟫_ℝ : ℝ) : EReal) +
    ((γ • scaledNormKernel 1 : ℝ → Set.Ioi (⊥ : EReal)) (max (x - (γ : ℝ)) 0) : EReal) ≤
      ((γ • scaledNormKernel 1 : ℝ → Set.Ioi (⊥ : EReal)) y : EReal)
  rw [hvalue, hvalue, ← EReal.coe_add, EReal.coe_le_coe_iff, RCLike.inner_apply, conj_trivial]
  rcases le_total (γ : ℝ) x with h | h
  · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - (γ : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self y) hγ.le]
  · rw [max_eq_right (by linarith), abs_zero, mul_zero, add_zero, sub_zero, sub_zero]
    calc
      x * y ≤ x * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) hx
      _ ≤ (γ : ℝ) * |y| := mul_le_mul_of_nonneg_right h (abs_nonneg y)

/-- Evaluating `nuclearSoftThresholdDiagonal γ A` unfolds the diagonal soft-thresholding formula.
-/
@[simp] theorem nuclearSoftThresholdDiagonal_apply
    {M N : ℕ} (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ) (i : Fin M) (j : Fin N) :
    nuclearSoftThresholdDiagonal γ A i j =
      if _ : i.1 = j.1 then
        if _ : i.1 < A.rank then max (A.singularValues i.1 - (γ : ℝ)) 0 else 0
      else 0 := by
  rw [nuclearSoftThresholdDiagonal, proxSingularValueDiagonal_apply,
    prox_smul_scaledNormKernel_one_of_nonneg γ (Matrix.singularValues_nonneg A i.1)]

end Matrix

namespace ERealFunction

/-- The `Γ₀` owner representing the nuclear-norm penalty on `RectangularMatrixSpace M N`. -/
abbrev nuclearNormPenalty {M N : ℕ} :
    RectangularMatrixSpace M N → Set.Ioi (⊥ : EReal) :=
  rectangularMatrixSingularValuePenalty (scaledNormKernel 1)

/-- The matrix `U * nuclearSoftThresholdDiagonal γ A * Vᵀ` attached to a chosen singular value
decomposition of `A`. -/
abbrev nuclearSoftThresholdSvdRecomposition {M N : ℕ}
    (γ : PosReal) (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ) :
    Matrix (Fin M) (Fin N) ℝ :=
  proxSvdRecomposition
    (γ • scaledNormKernel 1)
    (smul_mem_gammaZero
      (scaledNormKernel 1)
      (scaledNormKernel_mem_gammaZero 1)
      γ)
    A U V

/-- Evaluating `nuclearNormPenalty` at a matrix recovers the singular-value sum `‖A‖_*`. -/
@[simp] theorem nuclearNormPenalty_apply {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ) :
    (nuclearNormPenalty (matrixToEuclidean A) : EReal) = (‖A‖_* : ℝ) := by
  rw [nuclearNormPenalty, rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply,
    nuclearNorm, coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scaledNormKernel_apply, Real.norm_of_nonneg (Matrix.singularValues_nonneg A i.1)]
  simp

/-- Helper for Example 24.69: the absolute value kernel is even. -/
private theorem scaledNormKernel_one_even :
    Function.Even (scaledNormKernel 1 : ℝ → Set.Ioi (⊥ : EReal)) := fun x ↦ Subtype.ext (by
  rw [scaledNormKernel_apply, scaledNormKernel_apply, norm_neg])

/-- The nuclear-norm penalty belongs to `Γ₀(RectangularMatrixSpace M N)`. -/
theorem nuclearNormPenalty_mem_gammaZero {M N : ℕ} :
    nuclearNormPenalty ∈ Γ₀(RectangularMatrixSpace M N) :=
  rectangularMatrixSingularValuePenalty_mem_gammaZero_of_even (scaledNormKernel 1)
    (scaledNormKernel_mem_gammaZero 1) scaledNormKernel_one_even

/-- Helper for Example 24.69: scaling the nuclear-norm penalty scales the scalar kernel. -/
private theorem smul_nuclearNormPenalty_eq {M N : ℕ} (γ : PosReal) :
    (γ • nuclearNormPenalty : RectangularMatrixSpace M N → Set.Ioi (⊥ : EReal)) =
      rectangularMatrixSingularValuePenalty (γ • scaledNormKernel 1) := by
  funext x
  obtain ⟨A, rfl⟩ : ∃ A : Matrix (Fin M) (Fin N) ℝ, matrixToEuclidean A = x :=
    ⟨euclideanToMatrix x, matrixToEuclidean_euclideanToMatrix x⟩
  apply Subtype.ext
  rw [posReal_smul_apply, nuclearNormPenalty_apply,
    rectangularMatrixSingularValuePenalty_matrixToEuclidean_apply, nuclearNorm, ← EReal.coe_mul,
    Finset.mul_sum, coe_finset_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [posReal_smul_apply, scaledNormKernel_apply,
    Real.norm_of_nonneg (Matrix.singularValues_nonneg A i.1), ← EReal.coe_mul]
  simp

/-- Helper for Example 24.69: equal functions have equal proximity operators, whatever proofs of
membership in `Γ₀` are used. -/
private theorem proximityOperator_eq_of_eq {M N : ℕ}
    {f g : RectangularMatrixSpace M N → Set.Ioi (⊥ : EReal)}
    (hf : f ∈ Γ₀(RectangularMatrixSpace M N)) (hg : g ∈ Γ₀(RectangularMatrixSpace M N))
    (hfg : f = g) : Prox[f, hf] = Prox[g, hg] := by
  subst hfg
  rfl

/-- Bridge view: Example 24.69 is the `φ = γ • scaledNormKernel 1` specialization of the
canonical singular-value proximal recomposition formula from Proposition 24.68. -/
theorem prox_nuclearNormPenalty_eq_proxSvdRecomposition
    {M N : ℕ} (γ : PosReal)
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ)
    (hsvd : A = svdRecomposition A U V) :
    Prox[γ, nuclearNormPenalty, nuclearNormPenalty_mem_gammaZero] (matrixToEuclidean A) =
      matrixToEuclidean
        (proxSvdRecomposition
          (γ • scaledNormKernel 1)
          (smul_mem_gammaZero
            (scaledNormKernel 1)
            (scaledNormKernel_mem_gammaZero 1)
            γ)
          A U V) := by
  have heven : Function.Even (γ • scaledNormKernel 1 : ℝ → Set.Ioi (⊥ : EReal)) := fun x ↦
    Subtype.ext (by rw [posReal_smul_apply, posReal_smul_apply, scaledNormKernel_one_even])
  have hmem := smul_mem_gammaZero (scaledNormKernel 1 : ℝ → Set.Ioi (⊥ : EReal))
    (scaledNormKernel_mem_gammaZero 1) γ
  -- Rewrite the scaled penalty as the penalty of the scaled kernel, then apply Proposition 24.68.
  have hprox := proximityOperator_eq_of_eq
    (smul_mem_gammaZero _ (nuclearNormPenalty_mem_gammaZero (M := M) (N := N)) γ)
    (rectangularMatrixSingularValuePenalty_mem_gammaZero_of_even _ hmem heven)
    (smul_nuclearNormPenalty_eq γ)
  exact (congrFun hprox _).trans
    (prox_rectangularMatrixSingularValuePenalty_matrixToEuclidean_of_even _ hmem heven A U V hsvd)

/-- Example 24.69 (2): if
`A = svdRecomposition A U V` is a chosen singular value decomposition, then the scaled proximity
operator of the nuclear norm is the conjugation of the source soft-thresholded diagonal matrix
`nuclearSoftThresholdDiagonal γ A` from `(24.138)`, which is the `scaledNormKernel 1`
specialization of Proposition 24.68 and yields formula `(24.139)`. -/
theorem prox_nuclearNormPenalty_eq_orthogonal_conj_nuclearSoftThresholdDiagonal
    {M N : ℕ} (γ : PosReal)
    (A : Matrix (Fin M) (Fin N) ℝ)
    (U : Matrix.orthogonalGroup (Fin M) ℝ)
    (V : Matrix.orthogonalGroup (Fin N) ℝ)
    (hsvd : A = svdRecomposition A U V) :
    Prox[γ, nuclearNormPenalty, nuclearNormPenalty_mem_gammaZero] (matrixToEuclidean A) =
      matrixToEuclidean (nuclearSoftThresholdSvdRecomposition γ A U V) := by
  simpa [nuclearSoftThresholdSvdRecomposition] using
    prox_nuclearNormPenalty_eq_proxSvdRecomposition γ A U V hsvd

end ERealFunction

end
