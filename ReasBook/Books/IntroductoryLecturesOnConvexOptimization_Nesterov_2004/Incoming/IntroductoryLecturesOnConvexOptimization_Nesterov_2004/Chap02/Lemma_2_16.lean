/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_6_6
import ReasLib.Optimization.Algorithms.GradientDescent.Descent

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_16.lean
For a differentiable objective with `L`-Lipschitz gradient and `L > 0`, the gradient step of size
`1 / L` decreases the objective by at least `(1 / (2 * L)) * ‖∇ f x‖²` at every point.
The textbook statement on `ℝⁿ` is the specialization `E = EuclideanSpace ℝ (Fin n)`.

The Riesz identification transfers Lipschitz control of the gradient to the Fréchet derivative.
Differentiability and this Lipschitz bound give global smoothness. The quadratic upper bound
for a gradient step then gives the estimate at stepsize `1 / L`. -/
#check (_root_.gradient_step_value_descent_of_lipschitzGradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (f : E → ℝ) {L : ℝ} (hL : 0 < L),
      Differentiable ℝ f → LipschitzWith ⟨L, le_of_lt hL⟩ (∇ f) →
        ∀ (x : E), f (x - (1 / L) • ∇ f x) ≤ f x - (1 / (2 * L)) * ‖∇ f x‖ ^ (2 : ℕ))
