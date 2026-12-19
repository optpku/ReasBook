/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_31

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_32.lean:
Definition 6.32 [Chapter6_1.json:70]. A prox-function `d₁` on `Q₁` is continuous there and
unit strongly convex there with respect to the chosen norm `p`. A prox-center `x₀` is a feasible
minimizer of `d₁` on `Q₁` with the normalization `d₁ x₀ = 0`. Both predicates and their defining
projections come from `ReasLib.Analysis.Convex.ProxRegularizer` through `Definition_6_31`. -/
#check (@_root_.NesterovIsProxFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p], Set E → (E → ℝ) → Prop)

#check (@_root_.NesterovIsProxFunction.continuousOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p] {Q : Set E} {d : E → ℝ}
    [NesterovIsProxFunction p Q d], ContinuousOn d Q)

#check (@_root_.NesterovIsProxFunction.strongConvexOnWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {Q : Set E} {d : E → ℝ}
    [NesterovIsProxFunction p Q d], StrongConvexOnWith p 1 Q d)

#check (@_root_.NesterovIsProxCenter :
  ∀ {E : Type u}, Set E → (E → ℝ) → E → Prop)

#check (@_root_.NesterovIsProxCenter.mem :
  ∀ {E : Type u} {Q : Set E} {d : E → ℝ} {x₀ : E},
    NesterovIsProxCenter Q d x₀ → x₀ ∈ Q)

#check (@_root_.NesterovIsProxCenter.isMinOn :
  ∀ {E : Type u} {Q : Set E} {d : E → ℝ} {x₀ : E},
    NesterovIsProxCenter Q d x₀ → IsMinOn d Q x₀)

#check (@_root_.NesterovIsProxCenter.value_eq_zero :
  ∀ {E : Type u} {Q : Set E} {d : E → ℝ} {x₀ : E},
    NesterovIsProxCenter Q d x₀ → d x₀ = 0)
