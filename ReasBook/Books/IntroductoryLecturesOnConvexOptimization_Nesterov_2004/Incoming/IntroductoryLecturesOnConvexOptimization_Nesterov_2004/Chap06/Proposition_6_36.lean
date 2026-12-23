/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_47
import ReasLib.Analysis.Matrix.SpectralSmoothing

noncomputable section

open Matrix NormedSpace
open scoped RealSymmetricMatrixSpace

variable {n : ℕ}

/-- The smoothed maximal eigenvalue is μ log (Trace (exp (X / μ))), by diagonalization
and the trace formula for the exponentials of the eigenvalues. -/
theorem logSumExpMaxEigenvalueSmoothing_eq_matrixExponentialTrace
    (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n) :
    logSumExpMaxEigenvalueSmoothing μ X =
      (μ : ℝ) * Real.log
        (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ)))) := by
  rw [logSumExpMaxEigenvalueSmoothing_eq, RealSymmetricMatrixSpace.trace_exp_inv_smul]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_36.lean
Proposition 6.36. For a positive smoothing parameter, the spectral log-sum-exp
approximates the maximal eigenvalue within the additive error μ log n. -/
#check (_root_.RealSymmetricMatrixSpace.Smoothing.bounds :
  ∀ {n : ℕ} (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n),
    λ_max((X : Matrix (Fin n) (Fin n) ℝ)) ≤ logSumExpMaxEigenvalueSmoothing μ X ∧
      logSumExpMaxEigenvalueSmoothing μ X ≤
        λ_max((X : Matrix (Fin n) (Fin n) ℝ)) + (μ : ℝ) * Real.log (n : ℝ))

/- The derivative on symmetric directions is the Frobenius pairing with the normalized
exponential, equivalently the trace of the direction times that exponential. -/
#check (_root_.RealSymmetricMatrixSpace.Smoothing.fderiv_eq_inner :
  ∀ {n : ℕ} (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n),
    DifferentiableAt ℝ (logSumExpMaxEigenvalueSmoothing μ) X ∧
      ∀ H : 𝕊^n, fderiv ℝ (logSumExpMaxEigenvalueSmoothing μ) X H =
        ⟪RealSymmetricMatrixSpace.expGradient μ X, H⟫_F)

#check (_root_.RealSymmetricMatrixSpace.Smoothing.fderiv_eq_trace :
  ∀ {n : ℕ} (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n),
    DifferentiableAt ℝ (logSumExpMaxEigenvalueSmoothing μ) X ∧
      ∀ H : 𝕊^n, fderiv ℝ (logSumExpMaxEigenvalueSmoothing μ) X H =
        Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) *
          (RealSymmetricMatrixSpace.expGradient μ X : Matrix (Fin n) (Fin n) ℝ)))

#check (_root_.RealSymmetricMatrixSpace.coe_expGradient :
  ∀ {n : ℕ} (μ : {μ : ℝ // 0 < μ}) (X : 𝕊^n),
    (RealSymmetricMatrixSpace.expGradient μ X : Matrix (Fin n) (Fin n) ℝ) =
      (Matrix.trace (exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ))))⁻¹ •
        exp ((μ : ℝ)⁻¹ • (X : Matrix (Fin n) (Fin n) ℝ)))

section

variable (hn : 0 < n) (μ : {μ : ℝ // 0 < μ}) (X H : 𝕊^n)

/- In positive dimension, the supremum of the real spectrum is the top ordered eigenvalue. -/
#check (_root_.Matrix.IsHermitian.greatestEigenvalue_eq_eigenvalues₀
  (RealSymmetricMatrixSpace.isHermitian X) (by simpa using hn) :
    λ_max((X : Matrix (Fin n) (Fin n) ℝ)) =
      (RealSymmetricMatrixSpace.isHermitian X).eigenvalues₀ ⟨0, by simpa using hn⟩)

#check (_root_.RealSymmetricMatrixSpace.frobeniusInner_eq_trace_mul
  (RealSymmetricMatrixSpace.expGradient μ X) H :
    ⟪RealSymmetricMatrixSpace.expGradient μ X, H⟫_F =
      Matrix.trace ((H : Matrix (Fin n) (Fin n) ℝ) *
        (RealSymmetricMatrixSpace.expGradient μ X : Matrix (Fin n) (Fin n) ℝ)))

end

end
