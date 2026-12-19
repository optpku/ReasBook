/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_19
import ReasLib.Analysis.Calculus.Gradient.Hessian.Optimality

open scoped Gradient

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Theorem 1.4.20 is a source-facing item in second-order smooth optimization.

Relevant owner declarations sampled before refinement:
* `hessian` from `Definition_1_4_16`
* `isLocalMin_hasGradientAt_zero_of_differentiableAt` from `Theorem_1_4_13`
* `gradient_eq_zero_of_not_differentiableAt`
* `fderiv_gradient_isSymmetric_of_contDiffAt` from `Theorem_1_4_19`
* `ContinuousLinearMap.isPositive_iff`

Best owner abstractions:
* source-facing: the Hessian quadratic-form condition
  `∀ s, 0 ≤ inner ℝ (hessian f xStar s) s`
* bridge/view: the positive-operator conclusion
  `ContinuousLinearMap.IsPositive (hessian f xStar)` under `ContDiffAt ℝ 2 f xStar`

Primitive data:
* `f`
* `xStar`
* local minimality of `f` at `xStar`
* differentiability of `f` at `xStar`
* differentiability of `∇ f` at `xStar`

Derived API:
* vanishing gradient at `xStar`
* nonnegativity of the Hessian quadratic form at `xStar`
* positivity of the Hessian operator at `xStar` once Hessian symmetry is supplied canonically by
  `ContDiffAt.isSymmSndFDerivAt`

Source/core/bridge triage:
* source-facing: the combined first- and second-order necessary conditions
* core/canonical: `∇ f xStar = 0` together with the directional inequality
  `∀ s, 0 ≤ inner ℝ (hessian f xStar s) s`
* bridge/view: the `C²` upgrade to `ContinuousLinearMap.IsPositive`; Euclidean matrix
  restatements belong in separate Hessian-matrix view files

The public API therefore keeps the source-facing quadratic-form theorem as the main entry. The
positive-operator statement is retained only as the thin `C²` bridge that reuses the canonical
second-derivative symmetry owner instead of routing through a separate Euclidean coordinate view. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_4_20.lean
Theorem 1.4.20. The gradient vanishes and every directional Hessian quadratic form is
nonnegative at a local minimizer where the function and its gradient are differentiable.
The proof combines Fermat's theorem with the derivative test along affine lines. -/
#check (_root_.isLocalMin_gradient_eq_zero_and_hessian_quadratic_nonneg :
  ∀ {f : E → ℝ} {xStar : E}, DifferentiableAt ℝ f xStar →
    DifferentiableAt ℝ (∇ f) xStar → IsLocalMin f xStar →
      ∇ f xStar = 0 ∧ ∀ s : E, 0 ≤ inner ℝ (hessian f xStar s) s)

/- Under pointwise `C²` regularity, the Hessian's self-adjointness gives the
positive-operator form of the necessary condition. -/
#check (_root_.isLocalMin_gradient_eq_zero_and_hessian_isPositive :
  ∀ {f : E → ℝ} {xStar : E}, ContDiffAt ℝ 2 f xStar → IsLocalMin f xStar →
    ∇ f xStar = 0 ∧ ContinuousLinearMap.IsPositive (hessian f xStar))

end
