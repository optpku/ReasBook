/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_31
import ReasLib.Analysis.Convex.ProxRegularizer

universe u

/-
`ReasLib.Analysis.Convex.ProxRegularizer` contains the prox-function and normalized
prox-center predicates presented in Definition 6.31, together with the normalized lower
bound. The bound uses the unit strong convexity supplied by `hd₂.strongConvexOnWith`
and the feasible minimizer supplied by `hu₀.mem` and `hu₀.isMinOn`.
`StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem` in
`ReasLib.Analysis.Convex.StrongConvex.Seminorm` gives the quadratic growth estimate
at each feasible comparison point, and `hu₀.value_eq_zero` removes the center value.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_5.lean
Proposition 6.5: a normalized prox-center of a prox-function on `Q₂` gives the lower bound
`d₂ u ≥ (1 / 2) p(u - u₀)^2` at every feasible point `u ∈ Q₂`. -/
#check (@_root_.prox_center_quadratic_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {Q₂ : Set E} {d₂ : E → ℝ} {u₀ u : E},
    NesterovIsProxFunction p Q₂ d₂ → NesterovIsProxCenter Q₂ d₂ u₀ → u ∈ Q₂ →
    d₂ u ≥ (1 / 2 : ℝ) * (p (u - u₀)) ^ (2 : ℕ))
