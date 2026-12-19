/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_19
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.StrongConvex.Hessian


universe u

/- Primary domain: strong convexity on convex subsets of a complete real inner-product space,
expressed through intrinsic Loewner lower bounds on the Hessian operator.

Sampled owner-style declarations before refining this file:
* project `hessian` in `Definition_1_4_16`
* mathlib `StrongConvexOn`
* project `strongConvexOnWith_normSeminorm_iff` in `Definition_2_14`
* project `interior_lower_tangent_iff_hessian_lower_bound` in
  `ReasLib.Analysis.Convex.StrongConvex.Hessian`

Best owner abstraction on the intrinsic Hilbert-space layer:
* `StrongConvexOn Q μ f`

Primitive data:
* the convex set `Q` with nonempty interior
* the parameter `μ > 0`
* continuity of `f` on `Q`
* `C²` regularity of `f` on `interior Q`

Derived API:
* the pointwise Loewner lower bound `μ • id ℝ E ≤ hessian f x`, obtained by rewriting the
  seminorm Hessian criterion
* the ambient-norm bridge back to the chapter source-facing owner
  `StrongConvexOnWith (normSeminorm ℝ E) μ Q f`

Source/core/bridge triage:
* source-facing: the intrinsic Hessian characterization of strong convexity
* core/canonical: `StrongConvexOn Q μ f`
* bridge/view: the comparison with `StrongConvexOnWith (normSeminorm ℝ E) μ Q f`
-/

/- The Loewner comparison rewrites positivity of the shifted Hessian using its
self-adjointness and quadratic form. The interior tangent criterion converts the
quadratic-form bound to strong convexity, with continuity extending the interior
segment inequality to the boundary. The ambient norm gives the seminorm formulation. -/

#check (_root_.hessian_loewner_lower_bound_iff_quadratic_form_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hμ : 0 < μ) (hf_C2 : ContDiffOn ℝ 2 f (interior Q))
    {x : E} (hx : x ∈ interior Q),
    μ • (1 : E →L[ℝ] E) ≤ hessian f x ↔
      ∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f x h) h)

#check (_root_.strongConvexOn_iff_hessian_quadratic_form_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hμ : 0 < μ) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    (hf_cont : ContinuousOn f Q) (hf_C2 : ContDiffOn ℝ 2 f (interior Q)),
    StrongConvexOn Q μ f ↔
      ∀ x ∈ interior Q, ∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f x h) h)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_15.lean
For a continuous function on a convex set with nonempty interior, twice continuously
differentiable on the interior, strong convexity with positive modulus is equivalent to
the interior Loewner lower bound by that modulus times the identity. -/
#check (_root_.strongConvexOn_iff_hessian_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hμ : 0 < μ) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    (hf_cont : ContinuousOn f Q) (hf_C2 : ContDiffOn ℝ 2 f (interior Q)),
    StrongConvexOn Q μ f ↔
      ∀ x ∈ interior Q, μ • (1 : E →L[ℝ] E) ≤ hessian f x)

#check (_root_.strongConvexOnWith_normSeminorm_iff_hessian_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hμ : 0 < μ) (hQ_conv : Convex ℝ Q) (hQ_int : (interior Q).Nonempty)
    (hf_cont : ContinuousOn f Q) (hf_C2 : ContDiffOn ℝ 2 f (interior Q)),
    StrongConvexOnWith (normSeminorm ℝ E) μ Q f ↔
      ∀ x ∈ interior Q, μ • (1 : E →L[ℝ] E) ≤ hessian f x)
