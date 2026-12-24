/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_61
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_65
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Example_24_50
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_63

open Matrix
open ERealFunction
open scoped Gradient InnerProductSpace

noncomputable section

namespace ERealFunction

private theorem negativeBurgEntropyFinite_effectiveDomain_nonempty {N : ℕ} :
    Set.Nonempty
      (effectiveDomain
        (negativeBurgEntropyFinite :
          EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))) :=
  negativeBurgEntropyFinite_mem_gammaZero.2.nonempty

/-- Example 24.66 (1): the log-determinant barrier on real symmetric `N × N` matrices, viewed on
the Chapter 24 ambient Euclidean model, is the spectral pullback of the coordinatewise
negative-log barrier `φ(x) = -∑ i, log (x i)` on the strict positive orthant and `+∞`
elsewhere. -/
def logDetBarrier {N : ℕ} : SquareMatrixSpace N → Set.Ioi (⊥ : EReal) :=
  properSymmetricMatrixSpectralPullback
    negativeBurgEntropyFinite
    negativeBurgEntropyFinite_effectiveDomain_nonempty
    negativeBurgEntropyFinite_coordinatePermutationInvariant

/-- Coercing `logDetBarrier` back to `EReal` recovers the underlying spectral pullback owner. -/
@[simp] theorem logDetBarrier_apply {N : ℕ} (x : SquareMatrixSpace N) :
    (logDetBarrier x : EReal) =
      symmetricMatrixSpectralPullback negativeBurgEntropyFinite x := by
  simp [logDetBarrier]

/-- Helper for Example 24.66: coercion to `EReal` commutes with finite sums. -/
private theorem coe_finset_sum_real {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    ((∑ i ∈ s, a i : ℝ) : EReal) = ∑ i ∈ s, (a i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add, ih]

/-- Helper for Example 24.66: the negative Burg entropy is the sum of its coordinate terms. -/
private theorem negativeBurgEntropyFinite_eq_sum {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    (negativeBurgEntropyFinite x : EReal) = ∑ i, (negativeBurgEntropyIoi (x i) : EReal) :=
  rfl

/-- Helper for Example 24.66: on the strict positive orthant, the negative Burg entropy is
`-∑ i, log (x i)`. -/
private theorem negativeBurgEntropyFinite_apply_of_pos {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i, 0 < x i) :
    (negativeBurgEntropyFinite x : EReal) = ((-∑ i, Real.log (x i) : ℝ) : EReal) := by
  rw [negativeBurgEntropyFinite_eq_sum, ← Finset.sum_neg_distrib, coe_finset_sum_real]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [negativeBurgEntropyIoi_apply, negativeBurgEntropy, if_pos (hx i)]

/-- Helper for Example 24.66: off the strict positive orthant, the negative Burg entropy is `⊤`. -/
private theorem negativeBurgEntropyFinite_apply_of_not_pos {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    {i : Fin N} (hi : ¬0 < x i) : (negativeBurgEntropyFinite x : EReal) = ⊤ := by
  have hbot : ∀ s : Finset (Fin N), ∑ j ∈ s, (negativeBurgEntropyIoi (x j) : EReal) ≠ ⊥ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      exact EReal.add_ne_bot_iff.2 ⟨(negativeBurgEntropyIoi (x j)).2.ne', ih⟩
  rw [negativeBurgEntropyFinite_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    negativeBurgEntropyIoi_apply, negativeBurgEntropy, if_neg hi]
  exact EReal.top_add_of_ne_bot (hbot _)

/-- On a positive definite matrix, `logDetBarrier` evaluates to `-log (det A)`. -/
theorem logDetBarrier_apply_of_posDef {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosDef) :
    (logDetBarrier (matrixToEuclidean A) : EReal) = ((-Real.log A.det : ℝ) : EReal) := by
  have hpos : ∀ i, 0 < symmetricMatrixEigenvalues hA.isHermitian i := fun i ↦ by
    rw [symmetricMatrixEigenvalues_apply]
    exact hA.eigenvalues_pos i
  rw [logDetBarrier_apply, symmetricMatrixSpectralPullback_matrixToEuclidean_apply _ A
    hA.isHermitian, negativeBurgEntropyFinite_apply_of_pos hpos]
  -- The determinant is the product of the eigenvalues.
  have hdet : A.det = ∏ i, symmetricMatrixEigenvalues hA.isHermitian i := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    simp
  rw [hdet, Real.log_prod fun i _ ↦ (hpos i).ne']

/-- Off the positive-definite locus, `logDetBarrier` takes the value `+∞`. -/
theorem logDetBarrier_apply_of_not_posDef {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : ¬ A.PosDef) :
    (logDetBarrier (matrixToEuclidean A) : EReal) = ⊤ := by
  rw [logDetBarrier_apply]
  by_cases hH : A.IsHermitian
  · -- A symmetric matrix that is not positive definite has a nonpositive eigenvalue.
    rw [hH.posDef_iff_eigenvalues_pos] at hA
    obtain ⟨i, hi⟩ := not_forall.1 hA
    rw [symmetricMatrixSpectralPullback_matrixToEuclidean_apply _ A hH]
    refine negativeBurgEntropyFinite_apply_of_not_pos (i := i) ?_
    rwa [symmetricMatrixEigenvalues_apply]
  · exact symmetricMatrixSpectralPullback_apply_of_not_isHermitian _
      (by rwa [euclideanToMatrix_matrixToEuclidean])

/-- Example 24.66 (2): the log-determinant barrier belongs to `Γ₀(S^N)`. -/
theorem logDetBarrier_mem_gammaZero {N : ℕ} :
    logDetBarrier ∈ Γ₀(SquareMatrixSpace N) := by
  simpa [logDetBarrier] using
    (properSymmetricMatrixSpectralPullback_mem_gammaZero
      negativeBurgEntropyFinite
      negativeBurgEntropyFinite_effectiveDomain_nonempty
      negativeBurgEntropyFinite_coordinatePermutationInvariant
      negativeBurgEntropyFinite_mem_gammaZero)

/-- Example 24.66 (3): if `A = U (Diag λ(A)) Uᵀ` is an orthogonal diagonalization of a real
symmetric matrix `A`, then the proximal point of the log-determinant barrier at `A` is obtained
by conjugating the diagonal matrix with entries
`(λᵢ(A) + sqrt (λᵢ(A)^2 + 4)) / 2`. -/
theorem prox_logDetBarrier_eq_orthogonal_diagonal_positiveRoot
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (hU :
      A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
            (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) :
    Prox[logDetBarrier, logDetBarrier_mem_gammaZero] (matrixToEuclidean A) =
      matrixToEuclidean
        ((U : Matrix (Fin N) (Fin N) ℝ) *
            Matrix.diagonal
              (fun i : Fin N ↦
                (hA.eigenvalues i + Real.sqrt (hA.eigenvalues i ^ (2 : ℕ) + 4)) / 2) *
            (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) := by
  have hprox := prox_symmetricMatrixSpectralPullback_eq_orthogonal_diagonal_prox
    negativeBurgEntropyFinite negativeBurgEntropyFinite_mem_gammaZero
    negativeBurgEntropyFinite_coordinatePermutationInvariant A hA U hU
  -- Insert the coordinatewise formula for the proximity operator of the negative Burg entropy.
  rw [prox_negativeBurgEntropyFinite_eq_coordinatewise,
    ContinuousLinearEquiv.apply_symm_apply] at hprox
  simp only [symmetricMatrixEigenvalues_apply] at hprox
  exact hprox

/-- Helper for Example 24.66: on the strict positive orthant, the negative Burg entropy has the
gradient with coordinates `-1 / x i`. -/
private theorem hasGradientAt_negativeBurgEntropyFinite {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i, 0 < x i) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin N) ↦ (negativeBurgEntropyFinite y : EReal).toReal)
      ((EuclideanSpace.equiv (Fin N) ℝ).symm fun i ↦ -(x i)⁻¹) x := by
  -- Near `x` the entropy is the smooth function `-∑ i, log (y i)`.
  have hlog : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) ↦ -∑ i, Real.log (y i))
      (-∑ i, (x i)⁻¹ • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) x := by
    refine (HasFDerivAt.fun_sum fun i _ ↦ ?_).neg
    exact (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).hasFDerivAt.log (hx i).ne'
  rw [hasGradientAt_iff_hasFDerivAt]
  have hopen : ∀ᶠ y : EuclideanSpace ℝ (Fin N) in nhds x, ∀ i, 0 < y i :=
    Filter.eventually_all.2 fun i ↦
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ).continuous.continuousAt.eventually
        (lt_mem_nhds (hx i))
  refine (hlog.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hopen] with y hy
    rw [negativeBurgEntropyFinite_apply_of_pos hy, EReal.toReal_coe]
  · ext v
    rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    simp [mul_comm]

/-- Helper for Example 24.66: an orthogonal diagonalization of a positive definite matrix also
diagonalizes its inverse. -/
private theorem orthogonal_conj_diagonal_neg_inv_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.PosDef) (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (hU : A = (U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.isHermitian.eigenvalues *
      (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) :
    (U : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal (fun i ↦ -(hA.isHermitian.eigenvalues i)⁻¹) *
          (U : Matrix (Fin N) (Fin N) ℝ)ᵀ = -A⁻¹ := by
  have hUtU : (U : Matrix (Fin N) (Fin N) ℝ)ᵀ * (U : Matrix (Fin N) (Fin N) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).1 U.2
  have hUUt : (U : Matrix (Fin N) (Fin N) ℝ) * (U : Matrix (Fin N) (Fin N) ℝ)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).1 U.2
  have hdiag : Matrix.diagonal hA.isHermitian.eigenvalues *
      Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (hA.eigenvalues_pos i).ne'
  -- Multiply `A = U Λ Uᵀ` by `U Λ⁻¹ Uᵀ`.
  have hinv : A⁻¹ = (U : Matrix (Fin N) (Fin N) ℝ) *
      Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹) *
        (U : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      A * ((U : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹) *
            (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) =
          ((U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.isHermitian.eigenvalues *
            (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) * ((U : Matrix (Fin N) (Fin N) ℝ) *
              Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹) *
                (U : Matrix (Fin N) (Fin N) ℝ)ᵀ) :=
        congrArg (· * ((U : Matrix (Fin N) (Fin N) ℝ) *
          Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹) *
            (U : Matrix (Fin N) (Fin N) ℝ)ᵀ)) hU
      _ = (U : Matrix (Fin N) (Fin N) ℝ) * (Matrix.diagonal hA.isHermitian.eigenvalues *
            (((U : Matrix (Fin N) (Fin N) ℝ)ᵀ * (U : Matrix (Fin N) (Fin N) ℝ)) *
              Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹))) *
                (U : Matrix (Fin N) (Fin N) ℝ)ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hUtU, Matrix.one_mul, hdiag, Matrix.mul_one, hUUt]
  have hneg : Matrix.diagonal (fun i ↦ -(hA.isHermitian.eigenvalues i)⁻¹) =
      -Matrix.diagonal (fun i ↦ (hA.isHermitian.eigenvalues i)⁻¹) := by
    rw [Matrix.diagonal_neg]
  rw [hinv, hneg, Matrix.mul_neg, Matrix.neg_mul]

/-- Example 24.66 (5): at a positive definite matrix, the log-determinant barrier has gradient
`-A⁻¹` within the symmetric-matrix locus. The statement uses `HasGradientWithinAt`, because the
symmetric matrices form a proper subspace: gradients within it are not unique, and `gradientWithin`
would be an arbitrary choice among them. -/
theorem hasGradientWithinAt_logDetBarrier_of_posDef
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosDef) :
    HasGradientWithinAt
        (fun x : SquareMatrixSpace N ↦ (logDetBarrier x : EReal).toReal)
        (matrixToEuclidean (-A⁻¹))
        (symmetricMatrixLocus N)
        (matrixToEuclidean A) := by
  have hpos : ∀ i, 0 < symmetricMatrixEigenvalues hA.isHermitian i := fun i ↦ by
    rw [symmetricMatrixEigenvalues_apply]
    exact hA.eigenvalues_pos i
  have hentropy := hasGradientAt_negativeBurgEntropyFinite hpos
  obtain ⟨U, hU⟩ := exists_orthogonal_diagonalization hA.isHermitian
  -- Apply the spectral gradient formula from Proposition 24.63.
  have hgrad := hasGradientWithinAt_symmetricMatrixSpectralPullback negativeBurgEntropyFinite
    negativeBurgEntropyFinite_mem_gammaZero
    negativeBurgEntropyFinite_coordinatePermutationInvariant A hA.isHermitian
    hentropy.differentiableAt U hU
  rw [hentropy.gradient, ContinuousLinearEquiv.apply_symm_apply] at hgrad
  simp only [symmetricMatrixEigenvalues_apply] at hgrad
  rwa [orthogonal_conj_diagonal_neg_inv_eq hA U hU] at hgrad

/-- Example 24.66 (4): the restriction of the log-determinant barrier to the symmetric-matrix
locus is differentiable at every positive definite matrix. -/
theorem differentiableWithinAt_logDetBarrier_of_posDef
    {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.PosDef) :
    DifferentiableWithinAt ℝ
      (fun x : SquareMatrixSpace N ↦ (logDetBarrier x : EReal).toReal)
      (symmetricMatrixLocus N)
      (matrixToEuclidean A) :=
  (hasGradientWithinAt_logDetBarrier_of_posDef A hA).hasFDerivWithinAt.differentiableWithinAt

end ERealFunction
