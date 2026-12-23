/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_13
import ReasLib.Analysis.Convex.StrongConvex.FirstOrder

-- Declarations for this item will be appended below by the statement pipeline.

/- Primary domain: whole-space strong-convexity quadratic growth for stationary points on complete
real inner-product spaces.

Related declarations:
* `StrongConvexOnWith.norm_quadratic_growth_of_gradient_eq_zero` in the shared first-order owner
* `StrongConvexOnWith.quadratic_growth_of_hasGradientAt_zero` in the shared first-order owner
* `StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem` in `Definition_2_14`
* `f ∈ 𝓛^1[μ]` in `Definition_2_14`

Best owner abstraction:
* source-facing: the class hypothesis `f ∈ 𝓛^1[μ]`
* core/canonical: `StrongConvexOnWith.quadratic_growth_of_gradient_eq_zero`
* bridge/view: `StrongConvexOnWith.norm_quadratic_growth_of_gradient_eq_zero`, the
  ambient-norm specialization of the core theorem to the source class `𝓛^1[μ]`

Primitive data:
* the source-facing whole-space strong-convexity hypothesis `f ∈ 𝓛^1[μ]`
* differentiability at the stationary point
* the equation `∇ f xStar = 0`

Derived API:
* the quadratic-growth lower bound at arbitrary `x`

Source/core/bridge triage:
* source-facing: Theorem 2.9 on the textbook class surface `𝓛^1[μ]`
* core/canonical: `StrongConvexOnWith.quadratic_growth_of_gradient_eq_zero`
* bridge/view: the direct check of the shared ambient-norm theorem below
-/

open scoped Gradient StrongConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_9.lean
Theorem 2.9 gives ambient-norm quadratic growth from a differentiable stationary point for
the whole-space strong-convexity class `𝓛^1[μ]` from Definition 2.14. The checked theorem
specializes the seminorm growth bound associated with Definition 2.13 to the ambient norm. -/
#check (_root_.StrongConvexOnWith.norm_quadratic_growth_of_gradient_eq_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {f : E → ℝ} (hf : f ∈ 𝓛^1[μ]) {xStar x : E},
    DifferentiableAt ℝ f xStar → ∇ f xStar = 0 →
      f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ))
