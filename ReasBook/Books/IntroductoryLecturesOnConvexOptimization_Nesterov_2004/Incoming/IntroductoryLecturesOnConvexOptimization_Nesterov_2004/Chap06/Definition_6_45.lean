/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import ReasLib.Analysis.Matrix.SpectralSmoothing

open Matrix
open RealSymmetricMatrixSpace
open scoped BigOperators RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_45.lean
Definition 6.45 gives the entropy smoothing of the maximal eigenvalue on the real
symmetric matrix space `𝕊^n`. The potential is `X ↦ log (∑ i, exp (λᵢ(X)))`, where
the ordered eigenvalues are counted with multiplicity. `entropySmoothing` and its
evaluation `RealSymmetricMatrixSpace.Smoothing.logSumExp_apply` are defined in
`ReasLib.Analysis.Matrix.SpectralSmoothing`.
-/
#check (_root_.entropySmoothing : ∀ {n : ℕ}, 𝕊^n → ℝ)

/- The real Hermitian presentation uses the canonical subtype inclusion into `𝕊^n`.
The shared conversion and eigenvalue transport are in `ReasLib.Analysis.Matrix.Symmetric`.
The transport uses `Matrix.IsHermitian.eigenvalues_eq_eigenvalues_iff`: the ordered
eigenvalue list depends only on the underlying matrix. The `eigenvalues` notation
here uses the abbreviation from Chapter 5. -/
#check (_root_.RealSymmetricMatrixSpace.ofHermitian : ∀ {n : ℕ},
  {X : Matrix (Fin n) (Fin n) ℝ // X.IsHermitian} → 𝕊^n)

#check (_root_.RealSymmetricMatrixSpace.eigenvalues_ofHermitian : ∀ {n : ℕ}
    (X : {X : Matrix (Fin n) (Fin n) ℝ // X.IsHermitian}),
  eigenvalues (ofHermitian X) = X.2.eigenvalues)

/- On the symmetric view of a real Hermitian matrix, the potential uses the ordered
eigenvalues of the original Hermitian matrix. -/
#check (_root_.RealSymmetricMatrixSpace.Smoothing.logSumExp_ofHermitian : ∀ {n : ℕ}
    (X : {X : Matrix (Fin n) (Fin n) ℝ // X.IsHermitian}),
    entropySmoothing (ofHermitian X) =
      Real.log (∑ i : Fin n, Real.exp (X.2.eigenvalues i)))
