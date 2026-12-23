/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import ReasLib.Optimization.DifferentialOracle

open scoped Gradient

universe u

/- Definition 1.2.9 lies in the black-box optimization-oracle / differential-answer-map domain.

Source/core/bridge triage:
* source-facing: the textbook zero-, first-, and second-order oracle replies attached to an
  objective function;
* core/canonical: the Chapter 1 owner abstraction `Query → Answer` from Definition 1.2.2, with
  first- and second-order replies constrained by the pointwise owners `HasGradientAt` and
  `HasFDerivAt (∇ f)`;
* bridge/view: the Hessian matrix view from `Definition_1_4_16.lean`, which presents the owner
  Hessian operator `hessian f x` in coordinates.

Related differential validity predicates and oracle interfaces:
* `#check (Query → Answer)` in `Definition_1_2_2.lean`;
* `HasGradientAt` in `Definition_1_4_6.lean`, the pointwise owner for genuine first-order data;
* `SatisfiesExactLineSearch` in `Definition_1_6_3.lean`, which keeps `HasGradientAt` explicit
  rather than trusting the totalized gradient alone;
* `HasWeightedGradientSecondOrderExpansionAt` in `Definition_1_8_4.lean`, whose canonical bridge
  target is `HasGradientAt f g x ∧ HasFDerivAt (∇ f) H x`.

Owner abstraction:
* the oracle answer-map type `Query → Answer`

Primitive data:
* the objective function itself

Derived API:
* the zero-order value map `f`
* the first-order value-gradient map `x ↦ (f x, ∇ f x)` under the genuine-gradient owner
  `∀ x, HasGradientAt f (∇ f x) x`
* the second-order value-gradient-Hessian map `x ↦ (f x, ∇ f x, hessian f x)` under the genuine
  first- and second-order owners `HasGradientAt` and `HasFDerivAt (∇ f)`

The zero-order answer map is the objective itself, obtained by specializing `id` to the function
type. The first- and second-order answer maps are `OptimizationOracle.firstOrder` and
`OptimizationOracle.secondOrder`. Their explicit regularity assumptions guarantee that the
displayed answers give the actual differential data. -/

variable {E : Type u}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_9.lean
Definition 1.2.9 (1): a zero-order oracle for the objective function `f` returns the value
`f x` at the query point `x`. -/
#check (_root_.id : (E → ℝ) → E → ℝ)

section HigherOrder

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Definition 1.2.9 (2): for an objective whose displayed gradient answers are genuine, a
first-order oracle returns both the value and the gradient at the query point. -/
#check (_root_.OptimizationOracle.firstOrder :
  (f : E → ℝ) → (∀ x : E, HasGradientAt f (∇ f x) x) → E → ℝ × E)

/- Definition 1.2.9 (3): for an objective whose displayed gradient and Hessian answers are
genuine, a second-order oracle returns the value, the gradient, and the Hessian operator at the
query point. -/
#check (_root_.OptimizationOracle.secondOrder :
  (f : E → ℝ) →
    (∀ x : E, HasGradientAt f (∇ f x) x) →
    (∀ x : E, HasFDerivAt (∇ f) (_root_.hessian f x) x) →
    E → ℝ × E × (E →L[ℝ] E))

end HigherOrder
