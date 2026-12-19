/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_7
import ReasLib.Analysis.Convex.RegularizedMax.Approximation

universe u v

/- Proposition 6.7 lies in the chapter's prox-smoothed primal-objective approximation domain.

Relevant sampled owner declarations in this domain:
- `smoothedPrimalObjectiveMaximand` in `Chap06/Definition_6_30`, the chapter owner for the
  regularized dual maximand `u ↦ ⟪A x, u⟫ - \hat φ(u) - μ d₂(u)`;
- `smoothedPrimalObjective` in `Chap06/Definition_6_30`, the chapter owner for the smoothed primal
  objective `f_μ`;
- `NesterovIsProxCenter` in `Chap06/Definition_6_31`, the canonical owner for the normalized prox-center
  data used to derive `0 ≤ D₂`;
- `Real.sSup_le`, `le_csSup`, and `csSup_le` in mathlib, the canonical supremum API for passing
  from pointwise maximand bounds to the owner-level error bound.

Best owner abstraction:
- source-facing: Proposition 6.7's approximation bound comparing the zero-smoothed objective
  `f₀ = smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0` with the prox-smoothed objective
  `f_μ = smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ`;
- core/canonical: `smoothedPrimalObjective` and `smoothedPrimalObjectiveMaximand`;
- bridge/view: the prox-budget hypothesis `d₂(u) ≤ D₂` on `Q₂`, together with the normalized
  prox-center witness `NesterovIsProxCenter Q₂ d₂ u₀` that forces `0 ≤ D₂`.

Primitive data:
- the linear map `A`, feasible set `Q₂`, dual term `hatφ`, prox term `d₂`, and smoothing
  parameter `μ`;
- the normalized prox-center `u₀`;
- the prox budget `D₂` as an upper bound for `d₂` on `Q₂`.

Derived API:
- the pointwise owner-level sandwich
  `f₀(x) ≥ f_μ(x) ≥ f₀(x) - μ D₂`;
- the pointwise absolute-error bound
  `|f_μ(x) - f₀(x)| ≤ μ D₂`;
- the uniform error bound on the range supremum of that absolute error.

Source/core/bridge triage:
- source-facing: `smoothedPrimalObjective_sandwich`;
- core/canonical: `smoothedPrimalObjective`;
- bridge/view: `smoothedPrimalObjective_abs_sub_le` and
  `smoothedPrimalObjective_sSup_abs_sub_le`.

The previous revision erased the Chapter 6 smoothing owner and restated the proposition as a
generic theorem about arbitrary functions `f₀` and `fμ`. This refinement restores the proposition
to the canonical smoothing object from Definition 6.7 and derives the range-supremum error bound
from the owner-level pointwise estimate, using the prox-center normalization to discharge the
nonnegativity side condition on `μ D₂`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_7.lean
Proposition 6.7 compares the zero-smoothed and prox-smoothed primal objectives. -/
#check (_root_.smoothedPrimalObjective_sandwich :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q₂ : Set E₂} {hatφ d₂ : E₂ → ℝ}
    {μ D₂ : ℝ} {u₀ : E₂},
    0 ≤ μ → NesterovIsProxCenter Q₂ d₂ u₀ → (∀ u ∈ Q₂, d₂ u ≤ D₂) →
    ∀ x : E₁,
    smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x ≥
      smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x ∧
    smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x ≥
      smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x - μ * D₂)

#check (_root_.smoothedPrimalObjective_abs_sub_le :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q₂ : Set E₂} {hatφ d₂ : E₂ → ℝ}
    {μ D₂ : ℝ} {u₀ : E₂},
    0 ≤ μ → NesterovIsProxCenter Q₂ d₂ u₀ → (∀ u ∈ Q₂, d₂ u ≤ D₂) →
    ∀ x : E₁,
    |smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x -
        smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x| ≤
      μ * D₂)

#check (_root_.smoothedPrimalObjective_sSup_abs_sub_le :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {A : E₁ →L[ℝ] StrongDual ℝ E₂} {Q₂ : Set E₂} {hatφ d₂ : E₂ → ℝ}
    {μ D₂ : ℝ} {u₀ : E₂},
    0 ≤ μ → NesterovIsProxCenter Q₂ d₂ u₀ → (∀ u ∈ Q₂, d₂ u ≤ D₂) →
    sSup
        (Set.range fun x ↦
          |smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ x -
              smoothedPrimalObjective A Q₂ 0 hatφ d₂ 0 x|) ≤
      μ * D₂)
