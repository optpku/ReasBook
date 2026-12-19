/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_5_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_17
import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Estimates

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_5_11.lean
Lemma 1.5.11 (1): if `f ∈ C_M^{2,2}(ℝⁿ)`, then the first-order Taylor remainder of the
gradient at `x`, linearized by the Hessian `hessian f x`, is bounded by
`(M / 2) ‖y - x‖²`.
Proof sketch: write `∇ f y - ∇ f x` as the integral of the Hessian along the segment from `x`
to `y`, subtract the constant Hessian term at `x`, and estimate the resulting integral using
the global Lipschitz bound on `x ↦ hessian f x`.
-/
#check (_root_.HasLipschitzContinuousHessian.gradient_remainder_le :
  ∀ {M : NNReal} {f : E → ℝ}, f ∈ C22[M] → ∀ x y : E,
    ‖∇ f y - ∇ f x - hessian f x (y - x)‖ ≤ ((M : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_5_11.lean
Lemma 1.5.11 (2): if `f ∈ C_M^{2,2}(ℝⁿ)`, then the second-order Taylor remainder of `f` at
`x` is bounded by `(M / 6) ‖y - x‖³`.
Proof sketch: compose `f` with the segment `τ ↦ x + τ • (y - x)`, use the double-integral form
of the second-order Taylor remainder on `[0, 1]`, identify the quadratic part with
`secondOrderTaylorModelAt f x y`, and bound the cubic integrand by the Hessian Lipschitz
estimate together with `|⟪A d, d⟫| ≤ ‖A‖ ‖d‖²`.
-/
#check (_root_.HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le :
  ∀ {M : NNReal} {f : E → ℝ}, f ∈ C22[M] → ∀ x y : E,
    |f y - secondOrderTaylorModelAt f x y| ≤ ((M : ℝ) / 6) * ‖y - x‖ ^ (3 : ℕ))

/-- For `f ∈ C22[M]`, linearizing the gradient at `x` by the Hessian gives a remainder
at `y` of norm at most `(M / 2) ‖y - x‖²`. -/
theorem HasLipschitzContinuousHessian.gradient_deviation_le
    {M : NNReal} {f : E → ℝ} (hf : f ∈ C22[M]) (x y : E) :
    ‖∇ f y - ∇ f x - hessian f x (y - x)‖ ≤
      ((M : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ) :=
  HasLipschitzContinuousHessian.gradient_remainder_le hf x y
