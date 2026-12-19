/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_19
import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_7.lean
Definition 4.2.7. The textbook class `C_M^{2,2}`, written `C22[M]`, consists of twice
continuously differentiable real-valued functions whose second Fréchet derivative is globally
`M`-Lipschitz in operator norm. On a real Hilbert space the same bound holds for the
operator-valued Hessian. -/
#check (@_root_.HasLipschitzContinuousHessian :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], NNReal → (E → ℝ) → Prop)

#check (@_root_.HasLipschitzContinuousHessian.contDiff :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L3 : NNReal} {f : E → ℝ} [HasLipschitzContinuousHessian L3 f], ContDiff ℝ 2 f)

#check (@_root_.HasLipschitzContinuousHessian.sndFDeriv_lipschitz :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L3 : NNReal} {f : E → ℝ} [HasLipschitzContinuousHessian L3 f],
    LipschitzWith L3 (fun x ↦ fderiv ℝ (fderiv ℝ f) x))

#check (@_root_.HasLipschitzContinuousHessian.sndFDeriv_norm_sub_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L3 : NNReal} {f : E → ℝ} (_ : f ∈ C22[L3]) (x y : E),
    ‖fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y‖ ≤ (L3 : ℝ) * ‖x - y‖)

#check (@_root_.HasLipschitzContinuousHessian.lipschitz :
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {L3 : NNReal} {f : X → ℝ} (_ : f ∈ C22[L3]), LipschitzWith L3 (hessian f))

#check (@_root_.HasLipschitzContinuousHessian.norm_sub_le :
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {L3 : NNReal} {f : X → ℝ} (_ : f ∈ C22[L3]) (x y : X),
    ‖hessian f x - hessian f y‖ ≤ (L3 : ℝ) * ‖x - y‖)
