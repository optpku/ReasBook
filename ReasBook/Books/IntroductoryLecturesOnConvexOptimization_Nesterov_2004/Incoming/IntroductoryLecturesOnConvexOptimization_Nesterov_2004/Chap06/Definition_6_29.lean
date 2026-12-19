/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_31

/- The shared prox predicates and their projections are available through `Definition_6_31`.
`NesterovIsProxFunction p Q d` requires continuity of `d` on the feasible set `Q` in the
ambient topology and unit strong convexity on `Q` with respect to the chosen seminorm `p`,
which is a norm. The strong convexity condition is expressed by `StrongConvexOnWith`.
`NesterovIsProxCenter Q d x₀` requires that `x₀` belongs to `Q`, minimizes `d` there
in the sense of `IsMinOn`, and satisfies the normalization `d x₀ = 0`.
-/

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_29.lean: Definition 6.29. -/
#check (@_root_.NesterovIsProxFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p], Set E → (E → ℝ) → Prop)

#check (@_root_.NesterovIsProxFunction.continuousOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {Q : Set E} {d : E → ℝ}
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
