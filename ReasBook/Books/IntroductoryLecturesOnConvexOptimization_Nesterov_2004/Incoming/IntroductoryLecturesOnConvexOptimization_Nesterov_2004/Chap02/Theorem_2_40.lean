/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.StrongConvex.Seminorm

universe u

/- Primary domain: constrained strong convexity and quadratic growth with respect to an
arbitrary seminorm on a real module, including the case of complete real inner-product spaces.

Sampled owner-style declarations:
* `StrongConvexOnWith.lower_tangent_quadratic_of_hasGradientAt` in `Definition_2_14`
* `ConvexOn.isMinOn_iff_variational_inequality_of_hasGradientAt` in `Theorem_2_29`
* `StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem` in `Definition_2_14`
* `StrongConvexOn.quadratic_growth_of_isMinOn_of_mem` in `Theorem_2_30`

Best owner abstraction:
* source-facing/core: `StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem`
* bridge/view: the ambient-norm specialization `StrongConvexOn.quadratic_growth_of_isMinOn_of_mem`

Primitive data:
* the seminorm `p`
* the feasible set `Q`
* the objective `f`
* the strong-convexity hypothesis `hf : StrongConvexOnWith p μ Q f`
* the feasible minimizer data `hxStar_mem : xStar ∈ Q` and `hxStar : IsMinOn f Q xStar`

Derived API:
* the constrained owner quadratic-growth theorem on a feasible set
* the whole-space ambient-norm specialization from `Theorem_2_30`

Theorem 2.40 uses the general seminorm bound also referenced in `Definition_2_14`.
The bound holds at a feasible minimizer without a differentiability assumption. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_40.lean
Theorem 2.40. Constrained quadratic growth at a feasible minimizer. -/
#check (@_root_.StrongConvexOnWith.quadratic_growth_of_isMinOn_of_mem :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E]
    {p : Seminorm ℝ E} {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOnWith p μ Q f → ∀ {xStar : E}, xStar ∈ Q → IsMinOn f Q xStar →
    ∀ x : E, x ∈ Q → f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ))
