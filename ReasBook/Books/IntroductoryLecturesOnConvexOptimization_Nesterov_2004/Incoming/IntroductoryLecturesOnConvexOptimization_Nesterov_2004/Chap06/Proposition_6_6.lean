/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.RegularizedMaximizer

universe u

/- Proposition 6.6 lies in the convex dual-smoothing uniqueness domain.

Sampled owner-style declarations:
- mathlib `IsMaxOn` and `isMaxOn_iff`, the canonical maximizer owner and its textbook expansion;
- mathlib `StrongConvexOn`, the canonical owner for the displayed `1`-strong convexity estimate;
- mathlib `StrongConvexOn.strictConvexOn`, the passage from strong convexity to strict convexity;
- mathlib `StrictConcaveOn.eq_of_isMaxOn`, the canonical uniqueness theorem for maximizers of a
  strictly concave function.

Best owner abstraction:
- source-facing: uniqueness of a feasible maximizer of the regularized dual maximand;
- core/canonical: `u ∈ Q₂`, `IsMaxOn (...) Q₂ u`, and `StrongConvexOn Q₂ 1 d₂`;
- bridge/view: the derived strict concavity of `u ↦ ℓ u - φ u - μ * d₂ u` on `Q₂`.

Primitive data:
- the feasible set `Q₂`;
- the linear functional `ℓ`;
- the dual penalty `φ`;
- the prox term `d₂`;
- the positivity hypothesis `0 < μ`;
- the convexity hypothesis `ConvexOn ℝ Q₂ φ`;
- the strong-convexity hypothesis `StrongConvexOn Q₂ 1 d₂`.

Derived API:
- the feasible-maximizer hypotheses `u ∈ Q₂`, `v ∈ Q₂`, `IsMaxOn (...) Q₂ u`,
  and `IsMaxOn (...) Q₂ v`;
- uniqueness via `StrictConcaveOn.eq_of_isMaxOn`.

Source/core/bridge triage:
- source-facing: `ReasLib.Convex.eq_of_isMaxOn_regularizedLinear`;
- core/canonical: `IsMaxOn` and `StrongConvexOn`;
- bridge/view: strict concavity of the regularized maximand.

The previous file duplicated the canonical maximizer owner by introducing the local wrapper
`IsOptimalSolutionOn`, and it restated the strong-convexity owner as a raw Jensen inequality.
This refinement deletes that parallel API and states the proposition directly through the
canonical owners already used across the chapter and mathlib.
-/

-- Proof sketch: `StrongConvexOn Q₂ 1 d₂` makes `u ↦ -μ * d₂ u` strictly concave on `Q₂` when
-- `μ > 0`, the affine term `ℓ` is both convex and concave, and `-φ` is concave because `φ` is
-- convex. Hence the regularized maximand is strictly concave on `Q₂`, and
-- `StrictConcaveOn.eq_of_isMaxOn` shows that two feasible maximizers coincide.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_6.lean
Proposition 6.6: if `\hat φ` is convex on `Q₂`, `d₂` is `1`-strongly convex on `Q₂`, and
`μ > 0`, then the maximization problem
`max_{u ∈ Q₂} {ℓ(u) - \hat φ(u) - μ d₂(u)}` has at most one feasible maximizer. In particular,
whenever the smoothed maximizer exists, it is uniquely defined. -/
#check (_root_.ReasLib.Convex.eq_of_isMaxOn_regularizedLinear :
    ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q₂ : Set E} (ℓ : E →L[ℝ] ℝ) {d₂ φ : E → ℝ}
    (_ : ConvexOn ℝ Q₂ φ) (_ : StrongConvexOn Q₂ 1 d₂) {μ : ℝ} (_ : 0 < μ)
    {u v : E} (_ : u ∈ Q₂) (_ : v ∈ Q₂)
    (_ : IsMaxOn (fun w ↦ ℓ w - φ w - μ * d₂ w) Q₂ u)
    (_ : IsMaxOn (fun w ↦ ℓ w - φ w - μ * d₂ w) Q₂ v),
    u = v)
