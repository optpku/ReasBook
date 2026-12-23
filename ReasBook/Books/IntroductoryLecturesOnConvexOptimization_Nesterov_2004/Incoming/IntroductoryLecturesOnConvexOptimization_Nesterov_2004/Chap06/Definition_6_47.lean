/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_27
import ReasLib.Analysis.Matrix.SpectralSmoothing

open scoped BigOperators RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_47.lean
Definition 6.47 gives the log-sum-exp smoothing of the maximal eigenvalue of a real
symmetric matrix `X : 𝕊^n` with a positive smoothing parameter `μ`. It sums over the
intrinsic eigenvalue list of `X`, using the scaled exponential sum
`f_μ(X) = μ log (∑ i, exp (λ_i(X) / μ))`. At nonzero dimension the smoothing is the
vector potential `η` applied to those eigenvalue coordinates. The unit-parameter case
is `entropySmoothing` from Proposition 6.35.
-/
#check (_root_.logSumExpMaxEigenvalueSmoothing :
  ∀ {n : ℕ}, {μ : ℝ // 0 < μ} → 𝕊^n → ℝ)

#check (_root_.logSumExpMaxEigenvalueSmoothing_eq :
  ∀ {n : ℕ} (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n),
    _root_.logSumExpMaxEigenvalueSmoothing μ X =
      (μ : ℝ) * Real.log (∑ i : Fin n,
        Real.exp (RealSymmetricMatrixSpace.eigenvalues X i / (μ : ℝ))))

#check (_root_.logSumExpMaxEigenvalueSmoothing_eq_eta :
  ∀ {n : ℕ} [NeZero n] (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n),
    _root_.logSumExpMaxEigenvalueSmoothing μ X =
      η μ (WithLp.toLp 2 (RealSymmetricMatrixSpace.eigenvalues X)))
