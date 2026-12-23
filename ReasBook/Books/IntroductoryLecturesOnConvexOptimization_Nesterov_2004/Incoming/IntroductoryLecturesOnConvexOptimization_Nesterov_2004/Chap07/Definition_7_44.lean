/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Matrix.SpectralBounds
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_17

open scoped MatrixOrder RealSymmetricMatrixSpace

/-!
The space `𝕊^n` consists of real matrices self-adjoint for the identity bilinear form.
The cone `𝕊^n₊` consists of those with positive semidefinite underlying matrices.
The real spectral radius `ρ(X)` is the supremum of the absolute Hermitian eigenvalues by
`Matrix.IsHermitian.toReal_spectralRadius_eq_iSup_abs_eigenvalues`.

The cone constraints `τ I_n ± X ∈ 𝕊^n₊` express the two-sided ambient matrix-order bound
`-τ I_n ≤ X ≤ τ I_n`. The Hermitian spectral inequalities identify the real spectral radius
as the least nonnegative scalar satisfying those bounds. For `n = 0`, the cone constraints
are vacuous and the explicit condition `0 ≤ τ` gives zero as the least admissible scalar.
-/

#check (_root_.RealSymmetricMatrixSpace.semidefiniteBounds :
  ∀ {n : ℕ}, 𝕊^n → Set ℝ)

#check (_root_.RealSymmetricMatrixSpace.mem_semidefiniteBounds_iff :
  ∀ {n : ℕ} {X : 𝕊^n} {τ : ℝ}, τ ∈ RealSymmetricMatrixSpace.semidefiniteBounds X ↔
    0 ≤ τ ∧ -(τ • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ (X : Matrix (Fin n) (Fin n) ℝ) ∧
      (X : Matrix (Fin n) (Fin n) ℝ) ≤ τ • (1 : Matrix (Fin n) (Fin n) ℝ))

#check (_root_.RealSymmetricMatrixSpace.spectralRadius_mem_semidefiniteBounds :
  ∀ {n : ℕ} (X : 𝕊^n), ρ(X) ∈ RealSymmetricMatrixSpace.semidefiniteBounds X)

#check (_root_.RealSymmetricMatrixSpace.abs_eigenvalue_le_of_mem_semidefiniteBounds :
  ∀ {n : ℕ} {X : 𝕊^n} {τ : ℝ}, τ ∈ RealSymmetricMatrixSpace.semidefiniteBounds X →
    ∀ i : Fin n, |RealSymmetricMatrixSpace.eigenvalues X i| ≤ τ)

#check (_root_.RealSymmetricMatrixSpace.spectralRadius_le_of_mem_semidefiniteBounds :
  ∀ {n : ℕ} {X : 𝕊^n} {τ : ℝ}, τ ∈ RealSymmetricMatrixSpace.semidefiniteBounds X → ρ(X) ≤ τ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_44.lean
Definition 7.44. The spectral radius of a real symmetric matrix is the least nonnegative
real scalar `τ` such that `τ I_n - X` and `τ I_n + X` lie in the positive semidefinite cone. -/
#check (_root_.RealSymmetricMatrixSpace.isLeast_spectralRadius_semidefiniteBounds :
  ∀ {n : ℕ} (X : 𝕊^n), IsLeast (RealSymmetricMatrixSpace.semidefiniteBounds X) ρ(X))
