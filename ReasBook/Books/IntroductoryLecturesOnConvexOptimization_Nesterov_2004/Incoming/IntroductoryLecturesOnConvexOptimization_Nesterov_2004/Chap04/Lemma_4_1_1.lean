/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_5_11
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_2
import ReasLib.Optimization.Algorithms.Newton.QuadraticModel.Estimates

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {L : NNReal} {𝓕 : Set E} {f : E → ℝ}

/- Lemma 4.1.1 lies in the local Hessian-Lipschitz Taylor-remainder domain on complete real
inner-product spaces.

The hypothesis `HessianLipschitzOn L 𝓕 f` supplies the open convex domain, twice continuous
differentiability, and the operator-norm Hessian Lipschitz bound on `𝓕`. The gradient estimate
uses the ambient Hessian `hessian f x`, and the scalar estimate uses the quadratic Taylor
model `secondOrderTaylorModelAt f x`. Both estimates apply along the feasible segment. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Lemma_4_1_1.lean
Lemma 4.1.1 (1). If `f` has `L`-Lipschitz Hessian on `𝓕`, then for `x, y ∈ 𝓕` the
first-order Taylor remainder in the gradient is bounded by `(L / 2) * ‖y - x‖²`. -/
#check (_root_.HessianLipschitzOn.gradient_deviation_le :
    HessianLipschitzOn L 𝓕 f → ∀ (x y : E), x ∈ 𝓕 → y ∈ 𝓕 →
    ‖∇ f y - ∇ f x - hessian f x (y - x)‖ ≤
      ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))

/- Lemma 4.1.1 (2). If `f` has `L`-Lipschitz Hessian on `𝓕`, then for `x, y ∈ 𝓕` the
second-order Taylor remainder of `f` at `x` is bounded by `(L / 6) * ‖y - x‖³`. -/
#check (_root_.HessianLipschitzOn.secondOrderTaylorModel_error_le :
    HessianLipschitzOn L 𝓕 f → ∀ (x y : E), x ∈ 𝓕 → y ∈ 𝓕 →
    |f y - secondOrderTaylorModelAt f x y| ≤
      ((L : ℝ) / 6) * ‖y - x‖ ^ (3 : ℕ))
