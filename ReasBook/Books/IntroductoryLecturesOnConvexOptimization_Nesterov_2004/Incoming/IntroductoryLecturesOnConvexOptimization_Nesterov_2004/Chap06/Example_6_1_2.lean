/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Proposition_6_5
import ReasLib.Analysis.Convex.ProxRegularizer

universe u

/-
`ReasLib.Analysis.Convex.ProxRegularizer` contains the prox-function and normalized
prox-center predicates presented in Definition 6.31 and the lower bound in Proposition 6.5.
A prox-function `hd : NesterovIsProxFunction p Q d` is continuous on `Q` and supplies
unit strong convexity relative to the chosen norm `p` through `hd.strongConvexOnWith`.
A normalized prox-center `hx₀ : NesterovIsProxCenter Q d x₀` supplies feasibility,
minimality, and normalization through `hx₀.mem`, `hx₀.isMinOn`, and `hx₀.value_eq_zero`.
`StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem` gives quadratic growth from the
feasible minimizer, and normalization removes the center value. The source's differentiability
wording is auxiliary to this argument.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Example_6_1_2.lean
Example 6.1.2: a normalized prox-center of a prox-function on `Q` gives the quadratic lower
bound `d u ≥ (1 / 2) p(u - x₀)^2` at every feasible point `u ∈ Q`. -/
#check (@_root_.prox_center_quadratic_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {Q : Set E} {d : E → ℝ} {x₀ u : E},
    NesterovIsProxFunction p Q d → NesterovIsProxCenter Q d x₀ → u ∈ Q →
    d u ≥ (1 / 2 : ℝ) * (p (u - x₀)) ^ (2 : ℕ))
