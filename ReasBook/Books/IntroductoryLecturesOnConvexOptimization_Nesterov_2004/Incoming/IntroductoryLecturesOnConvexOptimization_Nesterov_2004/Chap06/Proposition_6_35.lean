/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_0_10
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_4_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_4_7_11
import ReasLib.Analysis.Matrix.PosSemidefPowerTrace
import ReasLib.Analysis.Matrix.PowerTrace
import ReasLib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Operator.Basic
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_33
import ReasLib.Analysis.Matrix.SpectralSmoothing.Hessian

noncomputable section

open Matrix NormedSpace RealSymmetricMatrixSpace
open scoped BigOperators Matrix.Norms.L2Operator RealSymmetricMatrixSpace

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_35.lean
Proposition 6.35. The entropy smoothing `E(X) = log (∑ᵢ exp (λᵢ(X)))` is twice
continuously Fréchet differentiable. Its Hessian quadratic form in a symmetric direction
is bounded above by the square of the Euclidean operator norm of that direction. -/
#check (_root_.entropySmoothing_contDiff_and_hessianQuadraticForm_le :
  ∀ n : ℕ,
    let G : NormedAddCommGroup (𝕊^n) :=
      @Submodule.normedAddCommGroup ℝ _ _ Matrix.instL2OpNormedAddCommGroup _ (𝕊^n)
    let S : @NormedSpace ℝ (𝕊^n) _ G.toSeminormedAddCommGroup :=
      @Submodule.normedSpace ℝ ℝ _ _ _ _
        Matrix.instL2OpNormedAddCommGroup.toSeminormedAddCommGroup
        Matrix.instL2OpNormedSpace _ _ (𝕊^n)
    @ContDiff ℝ _ (𝕊^n) G S ℝ _ _ 2 entropySmoothing ∧
      ∀ X H : 𝕊^n,
        (@iteratedFDeriv ℝ _ (𝕊^n) G S ℝ _ _ 2 entropySmoothing X) ![H, H] ≤
          ‖(H : Matrix (Fin n) (Fin n) ℝ)‖ ^ (2 : ℕ))

#check (_root_.entropySmoothing : ∀ {n : ℕ}, 𝕊^n → ℝ)

#check (_root_.entropySmoothing_eq_log_trace_exp :
  ∀ {n : ℕ} (X : 𝕊^n),
    entropySmoothing X = Real.log (Matrix.trace (exp (X : Matrix (Fin n) (Fin n) ℝ))))

example {n : ℕ} (X : 𝕊^n) :
    entropySmoothing X = logSumExp (WithLp.toLp 2 (eigenvalues X)) :=
  rfl

example {n : ℕ} (X : 𝕊^n) :
    entropySmoothing X = logSumExpMaxEigenvalueSmoothing (1 : PosReal) X := by
  rw [RealSymmetricMatrixSpace.Smoothing.logSumExp_apply]
  simp [logSumExpMaxEigenvalueSmoothing]

end
