/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_1

import ReasLib.Analysis.Calculus.ContDiff.Lipschitz

section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_5_5.lean
Proposition 1.5.5: if two functions belong to the textbook class `C^{k,p}_L(Q)`, written in
this file as `𝒞^{k,p}_{L}(Q)`, then any linear combination remains in the same class, with
Lipschitz constant `‖α₁‖₊ * L₁ + ‖α₂‖₊ * L₂`.
-/
#check (@_root_.taylorCoeffLipschitzClass.smul_add E _ _ :
  ∀ {k p : ℕ} {Q : Set E} {L₁ L₂ : NNReal} {f₁ f₂ : E → ℝ} {α₁ α₂ : ℝ},
    f₁ ∈ 𝒞^{k,p}_{L₁}(Q) → f₂ ∈ 𝒞^{k,p}_{L₂}(Q) →
      α₁ • f₁ + α₂ • f₂ ∈ 𝒞^{k,p}_{(‖α₁‖₊ * L₁ + ‖α₂‖₊ * L₂)}(Q))

end
