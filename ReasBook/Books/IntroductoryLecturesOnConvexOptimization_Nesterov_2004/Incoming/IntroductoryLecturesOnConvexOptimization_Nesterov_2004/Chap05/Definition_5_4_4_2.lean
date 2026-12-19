/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Matrix.SymmetricFrobenius

open Matrix
open scoped RealSymmetricMatrixSpace

attribute [instance] Matrix.identityFrobeniusNormedAddCommGroup Matrix.identityFrobeniusInnerProductSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_4_4_2.lean
Definition 5.4.4.2: the Frobenius pairing on `𝕊^n` is the inherited real inner product.
It is the trace `Tr(XᵀY)`, equivalently `Tr(YXᵀ)`, on the underlying matrices. The
inherited Frobenius norm is the square root of the nonnegative self-pairing.
The space is complete, and the ambient products `(XY)X` and `X^3` take values in `𝕊^n`. -/
#check (_root_.RealSymmetricMatrixSpace.frobeniusInner : ∀ {n : ℕ}, 𝕊^n → 𝕊^n → ℝ)

#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_def :
  ∀ {n : ℕ} (X Y : 𝕊^n), ⟪X, Y⟫_F =
    Matrix.trace ((X : Matrix (Fin n) (Fin n) ℝ)ᵀ * (Y : Matrix (Fin n) (Fin n) ℝ)))

#check (_root_.RealSymmetricMatrixSpace.norm_coe :
  ∀ {n : ℕ} (X : 𝕊^n), ‖X‖ = ‖(X : Matrix (Fin n) (Fin n) ℝ)‖)

#check (_root_.RealSymmetricMatrixSpace.norm_eq_sqrt_frobeniusInner :
  ∀ {n : ℕ} (X : 𝕊^n), ‖X‖ = Real.sqrt (⟪X, X⟫_F))

#check (_root_.RealSymmetricMatrixSpace.coe_sandwich :
  ∀ {n : ℕ} (X Y : 𝕊^n),
    (RealSymmetricMatrixSpace.sandwich X Y : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) * (Y : Matrix (Fin n) (Fin n) ℝ) *
        (X : Matrix (Fin n) (Fin n) ℝ))

#check (_root_.RealSymmetricMatrixSpace.coe_cube :
  ∀ {n : ℕ} (X : 𝕊^n),
    (RealSymmetricMatrixSpace.cube X : Matrix (Fin n) (Fin n) ℝ) =
      (X : Matrix (Fin n) (Fin n) ℝ) ^ (3 : ℕ))
