/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.Gradient.Hessian.Lipschitz
import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Estimates
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11

-- Declarations for this item will be appended below by the statement pipeline.

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Text 4.2.5 lies in the second-order smooth optimization domain on real Hilbert spaces.

Sampled owner-style declarations:
- `HasLipschitzContinuousHessian`
- `HasLipschitzContinuousHessian.norm_sub_le`
- `HasLipschitzContinuousHessian.gradient_remainder_le`
- `HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le`

Best owner abstraction:
- the Chapter 1 owner `HasLipschitzContinuousHessian M f`, written on theorem surfaces as
  `f ∈ C22[M]`

Primitive data:
- a function `f : E → ℝ`
- a Hessian-Lipschitz constant `M : NNReal`
- base and target points `x y : E`

Derived API:
- `HasLipschitzContinuousHessian.gradient_remainder_le`
- `HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le`

Source/core/bridge triage:
- source-facing: the gradient and second-order Taylor remainder bounds stated in Text 4.2.5
- core/canonical: the Chapter 1 owner `HasLipschitzContinuousHessian`
- bridge/view: evaluation of the owner theorems at the points `x` and `y`

Text 4.2.5 refers to the two Taylor remainder bounds from Chapter 1. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_5.lean: Gradient linearization remainder. -/
#check (_root_.HasLipschitzContinuousHessian.gradient_remainder_le :
  ∀ {M : NNReal} {f : E → ℝ}, f ∈ C22[M] → ∀ x y : E,
    ‖∇ f y - ∇ f x - hessian f x (y - x)‖ ≤ ((M : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_5.lean: Second-order Taylor model remainder. -/
#check (_root_.HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le :
  ∀ {M : NNReal} {f : E → ℝ}, f ∈ C22[M] → ∀ x y : E,
    |f y - secondOrderTaylorModelAt f x y| ≤ ((M : ℝ) / 6) * ‖y - x‖ ^ (3 : ℕ))

end
