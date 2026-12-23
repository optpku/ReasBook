/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_42
import ReasLib.Analysis.Matrix.PosSemidefPowerTrace
import ReasLib.Analysis.Matrix.DoublyStochastic
import ReasLib.LinearAlgebra.Matrix.OrthogonalGroup

open Matrix
open RealSymmetricMatrixSpace
open PositiveSemidefiniteCone
open scoped BigOperators MatrixOrder NNReal RealSymmetricMatrixSpace

noncomputable section

variable {n : ℕ}

/- Lemma 6.14 lies in the chapter's symmetric-matrix/Frobenius spectral-calculus domain.

Sampled owner-style declarations:
- Chapter 5 `𝕊^n` in `Definition_5_4_4_1`, the established owner for real symmetric matrices;
- Chapter 5 `𝕊^n₊`, `PositiveSemidefiniteCone.nnrpow`, and the induced notation `X ^ p` on
  `𝕊^n₊` in `Definition_5_4_4_3`, the established positive-semidefinite owner and its intrinsic
  nonnegative-power bridge;
- Chapter 5 `RealSymmetricMatrixSpace.frobeniusInner` in `Definition_5_4_4_2`, the established
  Frobenius owner `⟪·, ·⟫_F` on `𝕊^n`;
- mathlib `CFC.nnrpow`, the canonical ambient nonnegative-spectrum functional-calculus power.

Best owner abstraction:
- source-facing: the symmetric-matrix/Frobenius inequality of Lemma 6.14;
- core/canonical: the chapter carriers `𝕊^n`, `𝕊^n₊`, and `⟪·, ·⟫_F`;
- bridge/view: the ambient matrix real-power operation on a positive-semidefinite symmetric
  matrix, viewed back in `𝕊^n`.

Primitive data:
- nonnegative exponents `p q : ℝ≥0`;
- a positive-semidefinite symmetric matrix `X : 𝕊^n₊`;
- a symmetric direction `H : 𝕊^n`.

Derived API:
- the source-facing PSD power notation `X ^ p` on `𝕊^n₊`;
- the symmetric square `H ^ 2`.

Source/core/bridge triage:
- source-facing: Lemma 6.14 itself on symmetric matrices and the Frobenius pairing;
- core/canonical: `𝕊^n`, `𝕊^n₊`, `X ^ p` on `𝕊^n₊`, `⟪·, ·⟫_F`, and intrinsic eigenvalues on
  `𝕊^n`;
- bridge/view: the coercion from `𝕊^n₊` to `𝕊^n` and then to ambient matrices.

The intrinsic cone power `X ^ p` on `X : 𝕊^n₊` gives the single mixed trace term that appears
in Proposition 6.33.
-/

-- At a zero exponent the mixed trace vanishes and the Frobenius pairing is nonnegative.
-- For positive exponents, diagonalize `X` orthogonally and pair entries `(i,j)` and `(j,i)`.
-- For eigenvalues `a,b ≥ 0`, the combined weight satisfies
-- `a^p b^q + b^p a^q ≤ a^(p+q) + b^(p+q)`. This bounds the mixed trace by the
-- Frobenius pairing with `H²`. Fan's trace inequality then gives the eigenvalue pairing.

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_14.lean
For nonnegative exponents `p,q`, a positive semidefinite symmetric matrix `X`, and a real
symmetric matrix `H`, the single mixed trace term is bounded by the Frobenius pairing of
`X^(p+q)` with `H²`, and this is in turn bounded by the pairing of their eigenvalue vectors. -/
#check (_root_.RealSymmetricMatrixSpace.mixed_nnrpow_trace_le_eigenvalue_pairing :
  ∀ {n : ℕ} (p q : ℝ≥0) (X : 𝕊^n₊) (H : 𝕊^n),
    Matrix.trace
        (((((X ^ p : 𝕊^n₊) : Matrix (Fin n) (Fin n) ℝ) * (H : Matrix (Fin n) (Fin n) ℝ) *
          ((X ^ q : 𝕊^n₊) : Matrix (Fin n) (Fin n) ℝ))ᵀ) * (H : Matrix (Fin n) (Fin n) ℝ)) ≤
      ⟪(X ^ (p + q) : 𝕊^n₊), H ^ (2 : ℕ)⟫_F ∧
    ⟪(X ^ (p + q) : 𝕊^n₊), H ^ (2 : ℕ)⟫_F ≤
      ∑ i : Fin n, eigenvalues (X ^ (p + q) : 𝕊^n₊) i * eigenvalues (H ^ (2 : ℕ)) i)

/-- The squared overlap matrix of two real orthogonal bases is doubly stochastic. -/
theorem squared_overlap_matrix_mem_doubly_stochastic
    (UA UB : Matrix.unitaryGroup (Fin n) ℝ) :
    (fun i j : Fin n ↦ ((star UA.val * UB.val) i j) ^ (2 : ℕ) :
      Matrix (Fin n) (Fin n) ℝ) ∈ doublyStochastic ℝ (Fin n) := by
  exact orthogonal_entrywise_sq_mem_doubly_stochastic (star UA * UB)

/-- The trace pairing of two orthogonally diagonalized real matrices expands as a
weighted sum of the squared change-of-basis coefficients. -/
theorem unitary_diagonal_pairing_eq_sum_overlapSquares
    (UA UB : Matrix.unitaryGroup (Fin n) ℝ) (v w : Fin n → ℝ) :
    Matrix.trace ((UA.val * Matrix.diagonal v * star UA.val) *
        (UB.val * Matrix.diagonal w * star UB.val))
      = ∑ i : Fin n, ∑ j : Fin n, v i * ((star UA.val * UB.val) i j) ^ (2 : ℕ) * w j := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.trace_mul_orthogonal_diagonal_eq_sum_overlap_sq UA UB v w
