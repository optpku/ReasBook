/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Lemma_6_7
import ReasLib.Analysis.Convex.RegularizedMax.Gradient

universe u v

/- Lemma 6.2.2 lies in the chapter's smoothed primal objective / tangent-plane domain.

Sampled owner declarations:
- `smoothedPrimalObjectiveMaximand`, `smoothedPrimalObjective`, and
  `smoothedPrimalObjectiveArgmax` in `Chap06/Definition_6_30`, the chapter
  owners for the regularized dual maximand, the smoothed objective, and its
  canonical argmax set;
- `mem_smoothedPrimalObjectiveArgmax_iff` in `Chap06/Definition_6_30`, the
  thin bridge from argmax membership to the underlying feasible-maximizer
  conditions;
- `smoothedPrimalObjective_linearization_le_selected_dual_value` in
  `Chap06/Lemma_6_7`, the immediate source-facing chapter theorem that packages
  the supporting-nesterovHyperplane step for `hatf` together with the selected dual
  maximizer;
- `ConvexOn.lower_tangent_plane_of_hasGradientWithinAt` in
  `Chap02/Definition_2_2`, the project owner for the first-order supporting
  inequality on a convex feasible set;
- `smoothedPrimalObjective_argmax_unique_and_hasGradientWithinAt` in
  `Chap06/Proposition_6_24`, which confirms that the canonical Chapter 6
  gradient surface is expressed through `smoothedPrimalObjective`,
  `smoothedPrimalObjectiveArgmax`, and `A.flip`.

Best owner abstraction:
- source-facing: the one-point linearization bound at a selected dual argmax;
- core/canonical: `smoothedPrimalObjective`, `smoothedPrimalObjectiveArgmax`,
  `ConvexOn`, `HasGradientWithinAt`, and `A.flip`;
- bridge/view: a chosen point `u` in the canonical argmax owner together with
  the displayed gradient formula.

Primitive data:
- the dual-valued linear map `A`;
- the feasible sets `Q₁` and `Q₂`;
- the functions `hatf`, `hatφ`, and `d₂`;
- the smoothing parameter `μ₂`;
- the selected dual point `u`;
- convexity of `hatf` on `Q₁`;
- the canonical within-set gradient witness for `hatf` at the base point;
- the owner-level within-set gradient witness for the smoothed primal objective
  at the base point;
- membership of `u` in the canonical argmax set at `xhat`;
- pointwise nonnegativity of `d₂` at the selected dual point `u`.

Derived API:
- the value of the smoothed objective at the selected argmax;
- the supporting-nesterovHyperplane inequality for `hatf`;
- on `UniqueDiffWithinAt` sets, the displayed `gradientWithin` equality for the
  smoothed objective.

Source/core/bridge triage:
- source-facing: the theorem below;
- core/canonical: the owner declarations from `Definition_6_30` and
  `Definition_2_2`;
- bridge/view: the pointwise selected maximizer `u`.

The previous version introduced duplicate local owners
`smoothedObjectiveIntegrand`, `primalDualSmoothedObjective`, and
`IsSmoothedMaximizerSelectionOn`. Those were exact re-encodings of the Chapter 6
owners in `Definition_6_30`, so this file now states the source-facing lemma
directly against the canonical API.
-/

notation:max "smoothedPrimalObjective_linearization_le_selected_dual_value_of_explicit_gradient" => _root_.smoothedPrimalObjectiveArgmax.linearization_le_dualValue

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Lemma_6_2_2.lean
For a selected dual maximizer, the affine linearization at the base point using
the primal offset gradient plus the inverse Riesz image of the dual coupling
is bounded above by the selected dual value. On a set with a unique within-set
derivative, the supplied gradient witness identifies the canonical within-set
gradient of the smoothed objective and gives the same bound in that form.
-/
#check (_root_.smoothedPrimalObjectiveArgmax.linearization_le_dualValue :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} (hhatf_conv : ConvexOn ℝ Q₁ hatf)
    (hμ₂ : 0 ≤ μ₂) {u : E₂} {x xhat : E₁} (hx : x ∈ Q₁) (hxhat : xhat ∈ Q₁)
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat)
    (hhatf_grad :
      HasGradientWithinAt hatf (gradientWithin hatf Q₁ xhat) Q₁ xhat)
    (hd₂_nonneg : 0 ≤ d₂ u),
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
      inner ℝ
        (gradientWithin hatf Q₁ xhat +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip u))
        (x - xhat) ≤
      hatf x + A x u - hatφ u)

#check (_root_.smoothedPrimalObjective_gradientWithin_eq_add_dual :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {u : E₂} {xhat : E₁}
    (hfμ₂_grad :
      HasGradientWithinAt (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂)
        (gradientWithin hatf Q₁ xhat +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip u)) Q₁ xhat)
    (hQ₁_unique : UniqueDiffWithinAt ℝ Q₁ xhat),
    gradientWithin (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂) Q₁ xhat =
      gradientWithin hatf Q₁ xhat +
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip u))

#check (_root_.smoothedPrimalObjectiveArgmax.gradientWithin_linearization_le_dualValue :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} (hhatf_conv : ConvexOn ℝ Q₁ hatf)
    (hμ₂ : 0 ≤ μ₂) {u : E₂} {x xhat : E₁} (hx : x ∈ Q₁) (hxhat : xhat ∈ Q₁)
    (hu : u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ xhat)
    (hhatf_grad :
      HasGradientWithinAt hatf (gradientWithin hatf Q₁ xhat) Q₁ xhat)
    (hfμ₂_grad :
      HasGradientWithinAt (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂)
        (gradientWithin hatf Q₁ xhat +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip u)) Q₁ xhat)
    (hQ₁_unique : UniqueDiffWithinAt ℝ Q₁ xhat)
    (hd₂_nonneg : 0 ≤ d₂ u),
    smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂ xhat +
      inner ℝ
        (gradientWithin (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂) Q₁ xhat)
        (x - xhat) ≤
      hatf x + A x u - hatφ u)
