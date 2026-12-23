/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30

import ReasLib.Analysis.Convex.RegularizedMax.Gradient

universe u v

/- Lemma 6.7 lies in the chapter's smoothed primal objective / tangent-plane domain.

Sampled owner declarations:
- `smoothedPrimalObjectiveArgmax`, `smoothedPrimalObjectiveMaximand`, and
  `smoothedPrimalObjective` in `Chap06/Definition_6_30`, the chapter entries for the selected dual
  maximizer, the regularized dual maximand, and its supremum objective;
- `mem_smoothedPrimalObjectiveArgmax_iff` in `Chap06/Definition_6_30`, the thin bridge from the
  argmax owner to the underlying feasible-maximizer conditions;
- `ConvexOn.lower_tangent_plane_of_hasGradientWithinAt` in `Chap02/Definition_2_2`, the
  chapter entry for the first-order supporting inequality on a convex feasible set;
- mathlib `HasGradientWithinAt` / `gradientWithin`, the canonical within-set gradient layer.

Best owner abstraction:
- source-facing: Lemma 6.7's one-point linearization bound at a selected dual maximizer;
- core/canonical: `smoothedPrimalObjectiveArgmax`, `smoothedPrimalObjective`, `ConvexOn`, and
  `HasGradientWithinAt`;
- bridge/view: `mem_smoothedPrimalObjectiveArgmax_iff`, unpacking the argmax owner to feasibility
  and `IsMaxOn`.

Primitive data:
- `A`, `Q₁`, `Q₂`, `hatf`, `hatφ`, `d₂`, `μ₂`, `x`, `xhat`, and `u`;
- convexity of `hatf` on `Q₁`, which already packages convexity of `Q₁`;
- the source-facing argmax membership hypothesis at `xhat`;
- the within-set gradient witness for `hatf` at `xhat`;
- the sign hypotheses `0 ≤ μ₂` and `0 ≤ d₂ u`.

Derived API:
- the canonical smoothed objective value at `xhat`;
- the tangent-plane inequality for `hatf` at `xhat`;
- the bridge from argmax membership to the underlying `IsMaxOn` witness;
- the resulting affine upper bound against the selected dual value.

Source/core/bridge triage:
- source-facing: the theorem checked below;
- core/canonical: the owner declarations from `Definition_6_30`;
- bridge/view: the pointwise maximizer witness `u`.

The previous version rebuilt local owners `smoothedObjectiveIntegrand` and
`primalDualSmoothedObjective`. Those were exact duplicates of the chapter owners in
`Definition_6_30`, so this file checks the source-facing lemma directly against the canonical
API.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_7.lean
Lemma 6.7. Suppose `hatf` is convex on `Q₁` and its canonical within-set gradient is valid at
`xhat ∈ Q₁`. If `u` maximizes the penalized dual maximand at `xhat` on `Q₂`, with
`0 ≤ μ₂` and `0 ≤ d₂ u`, then the affine linearization using that gradient and the
coupling with `u` is bounded above by `hatf x + A x u - hatφ u` for every `x ∈ Q₁`. -/
#check (_root_.smoothedPrimalObjective_linearization_le_selected_dual_value :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₁]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂} {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ}
    (hhatf_conv : ConvexOn ℝ Q₁ hatf) (hμ₂ : 0 ≤ μ₂)
    {x xhat : E₁} (hx : x ∈ Q₁) (hxhat : xhat ∈ Q₁) {u : E₂}
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat)
    (hhatf_grad : HasGradientWithinAt hatf (gradientWithin hatf Q₁ xhat) Q₁ xhat)
    (hd₂_nonneg : 0 ≤ d₂ u),
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
      inner ℝ (gradientWithin hatf Q₁ xhat) (x - xhat) +
      A (x - xhat) u ≤
      hatf x + A x u - hatφ u)
