/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_17
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_8_5
import ReasLib.Analysis.Calculus.Gradient.Hessian.Optimality
import ReasLib.Analysis.Calculus.Gradient.Hessian.Matrix

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_4_21.lean
Theorem 1.4.21 gives a second-order sufficient condition for strict local optimality.
At a stationary point where the gradient is differentiable, a positive-definite
standard-basis Hessian supplies a uniform positive quadratic lower bound for the
Hessian operator. The intrinsic criterion uses that bound to dominate the
quadratic remainder from pairing the gradient linearization error with the
displacement. Both conclusions give a strict inequality on a punctured ball. -/
#check (_root_.ConvexAnalysis.strict_local_minimizer_of_hessian_posDef :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)},
    HasGradientAt f 0 xStar →
    DifferentiableAt ℝ (∇ f) xStar →
    (∇² f xStar).PosDef →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : EuclideanSpace ℝ (Fin n), y ≠ xStar → dist y xStar < δ → f xStar < f y)

#check (_root_.strict_local_minimizer_of_gradient_zero_of_hessian_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xStar : E} {μ : ℝ},
    HasGradientAt f 0 xStar →
    DifferentiableAt ℝ (∇ f) xStar →
    0 < μ →
    (∀ h : E, μ * ‖h‖ ^ (2 : ℕ) ≤ inner ℝ (hessian f xStar h) h) →
    ∃ δ : ℝ, 0 < δ ∧
      ∀ y : E, y ≠ xStar → dist y xStar < δ → f xStar < f y)
