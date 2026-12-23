/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.ProxRegularizer

universe u

/- A prox-function `d` is continuous and unit strongly convex on the feasible set `Q` with
respect to the chosen norm `p`. Its prox-center `x₀` is a feasible minimizer of `d` on `Q`,
together with the standard normalization `d x₀ = 0`. For each comparison point `x ∈ Q`,
`StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem` then gives the normalized lower bound
`(1 / 2) * (p (x - x₀)) ^ (2 : ℕ) ≤ d x`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_31.lean: Definition 6.31 [Chapter6_1.json:68]. -/
#check (@_root_.NesterovIsProxCenter :
  ∀ {E : Type u}, Set E → (E → ℝ) → E → Prop)

#check (@_root_.NesterovIsProxFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p], Set E → (E → ℝ) → Prop)

#check (@_root_.NesterovIsProxFunction.factStrongConvexOnWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {Q : Set E} {d : E → ℝ}
    [NesterovIsProxFunction p Q d], Fact (StrongConvexOnWith p 1 Q d))

#check (@_root_.NesterovIsProxCenter.isMinOnFact :
  ∀ {E : Type u} {Q : Set E} {d : E → ℝ} {x₀ : E},
    NesterovIsProxCenter Q d x₀ → Fact (IsMinOn d Q x₀))
