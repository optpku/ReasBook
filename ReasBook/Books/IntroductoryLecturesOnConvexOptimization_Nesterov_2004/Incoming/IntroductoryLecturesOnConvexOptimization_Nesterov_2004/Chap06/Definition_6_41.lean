/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import ReasLib.Analysis.Matrix.Symmetric
import ReasLib.Analysis.Matrix.Schatten

open Matrix RealSymmetricMatrixSpace

namespace RealSymmetricMatrixSpace

/- Lean surface notation for the textbook matrix absolute value on `𝕊^n`. -/
scoped macro:max "|" x:term:max "|" : term => `(RealSymmetricMatrixSpace.abs $x)

end RealSymmetricMatrixSpace

open scoped MatrixOrder RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_41.lean
Definition 6.41 [Chapter6_2.json:96] defines the spectral `p`-norm of a real symmetric matrix
as the `ℓ_p` norm of its eigenvalue vector for `p ∈ [1, ∞]`. The same norm is obtained from the
eigenvalues of the symmetric absolute value. The Frobenius pairing is inherited from Chapter 5,
and `D(λ)` denotes the diagonal matrix `Matrix.diagonal λ`. -/
#check (_root_.RealSymmetricMatrixSpace.spectralPNorm :
  ∀ {n : ℕ}, Set.Ici (1 : ENNReal) → 𝕊^n → ℝ)

#check (_root_.RealSymmetricMatrixSpace.abs : ∀ {n : ℕ}, 𝕊^n → 𝕊^n)

#check (_root_.RealSymmetricMatrixSpace.coe_abs :
  ∀ {n : ℕ} (X : 𝕊^n),
    ((|X| : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ) = CFC.abs (X : Matrix (Fin n) (Fin n) ℝ))

#check (_root_.RealSymmetricMatrixSpace.abs_nonneg :
  ∀ {n : ℕ} (X : 𝕊^n), 0 ≤ ((|X| : 𝕊^n) : Matrix (Fin n) (Fin n) ℝ))

#check (_root_.RealSymmetricMatrixSpace.spectralPNorm_eq_eigenvalueNorm :
  ∀ {n : ℕ} (p : Set.Ici (1 : ENNReal)) (X : 𝕊^n),
    spectralPNorm p X = ‖WithLp.toLp (p : ENNReal) (eigenvalues X)‖)

#check (_root_.RealSymmetricMatrixSpace.spectralPNorm_eq_abs_eigenvalueNorm :
  ∀ {n : ℕ} (p : Set.Ici (1 : ENNReal)) (X : 𝕊^n),
    spectralPNorm p X = ‖WithLp.toLp (p : ENNReal) (eigenvalues (|X|))‖)
