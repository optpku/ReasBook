/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_10
import ReasLib.Optimization.Algorithms.GradientDescent.Model

open scoped Gradient

universe u

/- Primary domain:
* first-order smooth optimization on real Hilbert spaces

Relevant owner-style declarations sampled before refining:
* `firstOrderTaylorModelAt` in `FirstOrderTaylorModel.lean`
* `quadraticallyRegularizedObjective` in `FirstOrderTaylorModel.lean`
* `gradient_quadratic_model_eq_completedSquare` in `FirstOrderTaylorModel.lean`
* `gradientMethod` in `Algorithm_1_6_1.lean`
* `isMinOn_univ_iff` in mathlib's `Order.Filter.Extr`
* `taylor_upper_bound_of_contDiffOne_withLipschitzGradient` in `Lemma_1_5_10.lean`

Source/core/bridge triage:
* source-facing: Proposition 1.8.1's quadratically regularized first-order Taylor model,
  its minimizer, and its global upper-approximation inequality
* core/canonical owner:
  `quadraticallyRegularizedObjective (firstOrderTaylorModelAt f xBar) (1 / h) xBar`
  together with `gradient_quadratic_model_eq_completedSquare`, `IsMinOn`, `gradientMethod`, and
  the smooth upper Taylor estimate from `Lemma_1_5_10`
* bridge/view: the owner completed-square rewrite, which turns the regularized model into a
  manifestly nonnegative quadratic error term

Primitive data:
* the objective `f`, the base point `xBar`, and the step size `h`
* the smoothness hypotheses `ContDiff ℝ 1 f` and `LipschitzWith L (∇ f)`

Derived API:
* the source-facing minimizer statement for the regularized first-order model
* the global upper-approximation inequality

The public API is therefore organized around the source-facing regularized first-order model.
Since the proposition uses only the Hilbert-space owners above and no coordinate-specific data,
the Euclidean matrix quadratic bridge is removed rather than retained as a parallel local API. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_8_1.lean
Proposition 1.8.1 (1): the regularized first-order Taylor model with quadratic parameter `1 / h`
is minimized at the first iterate of the constant-step gradient method.

Proof sketch: rewrite the regularized first-order model by completing the square around the
gradient step `xBar - h • ∇ f xBar`, identify that point with
`gradientMethod (fun _ ↦ h) f xBar 1`, using the owner theorem
`gradient_quadratic_model_eq_completedSquare`, and then use nonnegativity of the remaining
quadratic term. -/
#check (_root_.GradientDescent.isMinOn_regularized_gradientAffineModel :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xBar : E) {h : ℝ}, 0 < h →
    IsMinOn
      (quadraticallyRegularizedObjective (firstOrderTaylorModelAt f xBar) (1 / h) xBar)
      Set.univ
      (gradientMethod (fun _ ↦ h) f xBar 1))

/- Proposition 1.8.1 (2): if `f` belongs to the chapter's `C^{1,1}_L` owner class and
`0 < h` with `(L : ℝ) * h ≤ 1`, then the regularized first-order Taylor model with quadratic
parameter `1 / h` is a global upper approximation of `f`.

Proof sketch: apply the standard quadratic upper Taylor bound at `xBar` and compare the
coefficient `L / 2` with `((1 / h) / 2)` using `(L : ℝ) * h ≤ 1`. -/
#check (_root_.ReasLib.Analysis.Convex.le_regularized_gradientAffineModel :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} (f : E → ℝ) (xBar x : E) {h : ℝ},
    ContDiff ℝ 1 f → LipschitzWith L (∇ f) → 0 < h → (L : ℝ) * h ≤ 1 →
    f x ≤ quadraticallyRegularizedObjective (firstOrderTaylorModelAt f xBar) (1 / h) xBar x)
