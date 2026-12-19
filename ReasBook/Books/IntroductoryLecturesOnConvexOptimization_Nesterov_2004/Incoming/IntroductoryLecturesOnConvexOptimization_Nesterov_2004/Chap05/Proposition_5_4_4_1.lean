/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import ReasLib.Analysis.Matrix.SymmetricFrobenius

open Matrix RealSymmetricMatrixSpace
open scoped RealSymmetricMatrixSpace

#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_square_eq_trace_sandwich :
  ∀ {n : ℕ} (X Y : 𝕊^n),
    ⟪X, sandwich Y (1 : 𝕊^n)⟫_F =
      Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        (Y : Matrix (Fin n) (Fin n) ℝ)))

#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_one_sandwich_eq_trace :
  ∀ {n : ℕ} (X Y : 𝕊^n),
    ⟪(1 : 𝕊^n), sandwich Y X⟫_F =
      Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        (Y : Matrix (Fin n) (Fin n) ℝ)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Proposition_5_4_4_1.lean
Proposition 5.4.4.1: On the real symmetric-matrix space `𝕊^n`, the intrinsic square
`sandwich Y 1` has ambient value `Y²`. Its Frobenius pairing with `X` is the trace of
the ambient sandwich product `(Y * X) * Y`, by the trace formula for the restricted
Frobenius pairing, symmetry of `X`, and cyclicity of trace. Pairing the identity matrix
with `sandwich Y X` recovers that same trace. -/
#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_square_trace_sandwich :
  ∀ {n : ℕ} (X Y : 𝕊^n),
    ⟪X, sandwich Y (1 : 𝕊^n)⟫_F =
        Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
          (Y : Matrix (Fin n) (Fin n) ℝ)) ∧
      Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        (Y : Matrix (Fin n) (Fin n) ℝ)) = ⟪(1 : 𝕊^n), sandwich Y X⟫_F)

/-- For real symmetric matrices `X` and `Y`, the trace of `(Y * X) * Y` is the Frobenius
pairing of `X` with the symmetric square of `Y` and the pairing of the identity with
`sandwich Y X`. -/
theorem frobenius_trace_identity_for_real_symmetric_matrices
    {n : ℕ} (X Y : 𝕊^n) :
    ⟪X, sandwich Y (1 : 𝕊^n)⟫_F =
        Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
          (Y : Matrix (Fin n) (Fin n) ℝ)) ∧
      Matrix.trace ((Y : Matrix (Fin n) (Fin n) ℝ) * (X : Matrix (Fin n) (Fin n) ℝ) *
        (Y : Matrix (Fin n) (Fin n) ℝ)) = ⟪(1 : 𝕊^n), sandwich Y X⟫_F := by
  exact RealSymmetricMatrixSpace.frobeniusInner_square_trace_sandwich X Y
