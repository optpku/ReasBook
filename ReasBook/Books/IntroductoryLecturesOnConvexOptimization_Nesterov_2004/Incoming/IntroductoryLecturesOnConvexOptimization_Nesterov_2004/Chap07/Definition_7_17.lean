/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Matrix.Spectrum

open scoped RealSymmetricMatrixSpace

scoped[RealSymmetricMatrixSpace] notation "ρ(" X ")" =>
  ENNReal.toReal (spectralRadius ℝ (Subtype.val X))

variable {n : ℕ} (X : 𝕊^n)

-- The Hermitian spectral theorem identifies the real spectrum with the range of the eigenvalue
-- family. The spectral radius is the supremum of the absolute values of those spectral points.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_17.lean
Definition 7.17: for `X ∈ 𝕊^n`, the spectral radius is the real number `ρ(X)`. -/
#check (_root_.Matrix.IsHermitian.toReal_spectralRadius_eq_iSup_abs_eigenvalues
  (RealSymmetricMatrixSpace.isHermitian X) :
  ρ(X) = ⨆ i : Fin n, |RealSymmetricMatrixSpace.eigenvalues X i|)

#check (_root_.Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues
  (RealSymmetricMatrixSpace.isHermitian X) :
  spectrum ℝ (X : Matrix (Fin n) (Fin n) ℝ) =
    Set.range (RealSymmetricMatrixSpace.eigenvalues X))
