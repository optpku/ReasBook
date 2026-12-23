/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_31

/- Definition 6.7 lies in the chapter's prox-function smoothing domain.

Shared declarations:
- `smoothedPrimalObjective`, presented in `Definition_6_30`, gives
  the regularized maximization formula, specialized here to zero smooth part;
- `smoothedPrimalObjectiveArgmax`, presented in `Definition_6_30`, gives the
  associated maximizer layer `u_μ(x)`;
- `NesterovIsProxFunction`, presented in `Definition_6_31`, expresses the
  prox-function hypothesis on `d₂`;
- `NesterovIsProxCenter`, presented in `Definition_6_31`, expresses the
  normalized prox-center condition.

Best owner abstraction:
- source-facing: the prox-smoothed approximation `f_μ` together with its
  associated maximizer layer `u_μ(x)`;
- core/canonical: `smoothedPrimalObjective A Q₂ 0 hatφ d₂ μ` and
  `smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ`;
- bridge/view: the prox-regularizer assumptions `NesterovIsProxFunction p Q₂ d₂` and
  `NesterovIsProxCenter Q₂ d₂ u₀`, together with the membership specification
  `u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ x ↔
    u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ x) Q₂ u`.

Primitive data:
- the feasible dual set `Q₂`, the dual penalty `hatφ`, the prox-function `d₂`,
  the smoothing parameter `μ`, and the linear map `A`;
- the prox-function and prox-center hypotheses, already owned by
  `NesterovIsProxFunction` and `NesterovIsProxCenter`.

Derived API:
- the smoothed objective itself, via `smoothedPrimalObjective` with zero smooth
  part;
- the canonical argmax set for the textbook point `u_μ(x)`, via
  `smoothedPrimalObjectiveArgmax`;
- its pointwise supremum formula, via `smoothedPrimalObjective_apply`;
- the pointwise maximizer specification, via
  `mem_smoothedPrimalObjectiveArgmax_iff`.

The shared objective, argmax family, and prox predicates give the general API.
The pointwise checks specialize the objective to zero primal offset and express
membership in the argmax set as feasible maximality.
-/

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_7.lean
Definition 6.7. Nesterov's prox-smoothed approximation `f_μ` is
`smoothedPrimalObjective` with zero primal offset. Its real supremum equals
the maximum when a feasible maximizer exists.
-/
#check (_root_.smoothedPrimalObjective :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂)
    (hatf : E₁ → ℝ) (hatφ d₂ : E₂ → ℝ) (μ : ℝ), E₁ → ℝ)

#check (_root_.smoothedPrimalObjective_apply :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂)
    (hatf : E₁ → ℝ) (hatφ d₂ : E₂ → ℝ) (μ : ℝ) (x : E₁),
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ x =
      hatf x + sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ x '' Q₂))

/- Definition 6.7 uses a prox-function `d₂`, continuous and unit strongly convex
on `Q₂` with respect to `p`, and a prox-center `u₀`, a feasible minimizer
normalized by `d₂ u₀ = 0`. -/
#check (@_root_.NesterovIsProxFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Seminorm ℝ E) [Seminorm.IsNorm p], Set E → (E → ℝ) → Prop)

#check (@_root_.NesterovIsProxCenter :
  ∀ {E : Type u}, Set E → (E → ℝ) → E → Prop)

/- Definition 6.7's textbook maximizer `u_μ(x)` is represented by membership
in the set of feasible maximizers at `x`. -/
#check (_root_.smoothedPrimalObjectiveArgmax :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ : ℝ),
    E₁ → Set E₂)

#check (_root_.mem_smoothedPrimalObjectiveArgmax_iff :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ : ℝ)
    (x : E₁) (u : E₂),
    u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ x ↔
      u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ x) Q₂ u)

section

variable {E₁ : Type u} {E₂ : Type v}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
variable (p : Seminorm ℝ E₂) [Seminorm.IsNorm p]

variable
  (A : E₁ →L[ℝ] StrongDual ℝ E₂)
  (Q₂ : Set E₂) (hatφ d₂ : E₂ → ℝ) (μ : ℝ) (u₀ : E₂) (x : E₁) (u : E₂)

set_option linter.hashCommand false in
#check (smoothedPrimalObjective A Q₂ (0 : E₁ → ℝ) hatφ d₂ μ x : ℝ)

set_option linter.hashCommand false in
#check (show smoothedPrimalObjective A Q₂ (0 : E₁ → ℝ) hatφ d₂ μ x =
    sSup (smoothedPrimalObjectiveMaximand A hatφ d₂ μ x '' Q₂) from by
  simpa only [Pi.zero_apply, zero_add] using
    smoothedPrimalObjective_apply A Q₂ (0 : E₁ → ℝ) hatφ d₂ μ x)

set_option linter.hashCommand false in
#check (smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ x : Set E₂)

set_option linter.hashCommand false in
#check (NesterovIsProxFunction p Q₂ d₂ : Prop)

set_option linter.hashCommand false in
#check (NesterovIsProxCenter Q₂ d₂ u₀ : Prop)

set_option linter.hashCommand false in
#check (u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ x : Prop)

set_option linter.hashCommand false in
#check (mem_smoothedPrimalObjectiveArgmax_iff A Q₂ hatφ d₂ μ x u :
  u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ x ↔
    u ∈ Q₂ ∧ IsMaxOn (smoothedPrimalObjectiveMaximand A hatφ d₂ μ x) Q₂ u)

end
