/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import ReasLib.Analysis.Normed.QuadraticBounds
import ReasLib.Analysis.Convex.StrongConvex.Lipschitz

universe u

/- Proposition 3.41 compares a quadratic lower bound and a linear upper bound on the same
objective gap. On a common feasible set, strong convexity gives quadratic growth at the minimizer
and Lipschitz continuity gives the upper estimate. The whole-space bound specializes the feasible
set to `Set.univ`. Proposition 3.41 uses the gap from the minimizer; the related closed-ball
estimate in Theorem 3.54 bounds the gap from the infimum of the objective on a closed ball. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_41.lean
Proposition 3.41. -/
#check (@_root_.norm_sub_le_two_mul_div_of_growth_bounds :
  ∀ {E : Type u} [NormedAddCommGroup E] {f : E → ℝ} {μ M : ℝ} {x₀ xStar : E},
    0 < μ →
    0 ≤ M →
    (μ / 2) * ‖x₀ - xStar‖ ^ (2 : ℕ) ≤ f x₀ - f xStar →
    f x₀ - f xStar ≤ M * ‖x₀ - xStar‖ →
    ‖x₀ - xStar‖ ≤ 2 * M / μ)

#check (@_root_.StrongConvexOn.norm_sub_le_two_mul_div_of_lipschitzOnWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f : E → ℝ} {μ : ℝ} {M : NNReal} {x₀ xStar : E},
    StrongConvexOn Q μ f →
    0 < μ →
    LipschitzOnWith M f Q →
    xStar ∈ Q →
    IsMinOn f Q xStar →
    x₀ ∈ Q →
    ‖x₀ - xStar‖ ≤ 2 * (M : ℝ) / μ)

#check (@_root_.StrongConvexOn.norm_sub_le_two_mul_div_of_lipschitzWith :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {μ : ℝ} {M : NNReal} {xStar : E},
    StrongConvexOn Set.univ μ f →
    0 < μ →
    LipschitzWith M f →
    IsMinOn f Set.univ xStar →
    ∀ x₀ : E, ‖x₀ - xStar‖ ≤ 2 * (M : ℝ) / μ)
