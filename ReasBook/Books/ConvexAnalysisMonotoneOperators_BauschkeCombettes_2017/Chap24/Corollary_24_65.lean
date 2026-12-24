/-
Authors: Yifan Bai, Zichen Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@27b1884b425e21534fa998f6ea571f578671cc34:ReasBook/Books/ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017/README.md (Contributors).
-/

import Mathlib
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap12.ProximityOperator
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Proposition_16_44
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap16.Theorem_16_56
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Corollary_24_62
import ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap24.Proposition_24_63

open Matrix
open ERealFunction
open scoped InnerProductSpace

section

variable {N : ℕ}
variable (φ : EuclideanSpace ℝ (Fin N) → Set.Ioi (⊥ : EReal))
variable (hφ : φ ∈ Γ₀(EuclideanSpace ℝ (Fin N)))
variable (hφsymm : CoordinatePermutationInvariant φ)

/-- Corollary 24.65: if `φ ∈ Γ₀(ℝ^N)` is symmetric, if `A` is a real symmetric `N × N` matrix,
and if `U` is an orthogonal matrix satisfying `A = U (Diag λ(A)) Uᵀ`, then the proximity
operator of the spectral pullback `φ ∘ λ` at `A` is the conjugate by `U` of the diagonal matrix
whose diagonal is `Prox_φ (λ(A))`. -/
theorem prox_symmetricMatrixSpectralPullback_eq_orthogonal_diagonal_prox
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian)
    (U : Matrix.orthogonalGroup (Fin N) ℝ)
    (hU :
      A = (↑U : Matrix (Fin N) (Fin N) ℝ) * Matrix.diagonal hA.eigenvalues *
            (↑U : Matrix (Fin N) (Fin N) ℝ)ᵀ) :
    Prox[
      properSymmetricMatrixSpectralPullback φ hφ.2.nonempty hφsymm,
      properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
    ] (matrixToEuclidean A) =
      matrixToEuclidean
        ((↑U : Matrix (Fin N) (Fin N) ℝ) *
            Matrix.diagonal
              ((EuclideanSpace.equiv (Fin N) ℝ)
                (Prox[φ, hφ] (symmetricMatrixEigenvalues hA))) *
            (↑U : Matrix (Fin N) (Fin N) ℝ)ᵀ) := by
  have hF := properSymmetricMatrixSpectralPullback_mem_gammaZero φ hφ.2.nonempty hφsymm hφ
  have hsub := (eq_proximityOperator_iff_sub_mem_subdifferential hφ
    (symmetricMatrixEigenvalues hA) (Prox[φ, hφ] (symmetricMatrixEigenvalues hA))).1 rfl
  generalize Prox[φ, hφ] (symmetricMatrixEigenvalues hA) = p at hsub ⊢
  symm
  refine (eq_proximityOperator_iff_sub_mem_subdifferential hF _ _).2 ?_
  -- `A` and its candidate proximal point are diagonalized by the same matrix `U`.
  have hdiff : A - (↑U : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) p) * (↑U : Matrix (Fin N) (Fin N) ℝ)ᵀ =
      (↑U : Matrix (Fin N) (Fin N) ℝ) *
        Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) (symmetricMatrixEigenvalues hA - p)) *
        (↑U : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    have hdiag : Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ)
          (symmetricMatrixEigenvalues hA - p)) =
        Matrix.diagonal hA.eigenvalues -
          Matrix.diagonal ((EuclideanSpace.equiv (Fin N) ℝ) p) := by
      rw [Matrix.diagonal_sub]
      rfl
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul]
    exact congrArg (· - _) hU
  have hmem := orthogonalDiagonal_mem_subdifferential_spectralPullback φ hφ hφsymm U hsub
  rw [← hdiff] at hmem
  convert hmem using 1
  ext i
  simp

end
