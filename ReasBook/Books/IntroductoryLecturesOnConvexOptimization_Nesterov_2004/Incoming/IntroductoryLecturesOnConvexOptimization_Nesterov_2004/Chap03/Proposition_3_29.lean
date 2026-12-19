/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopRegularity

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_29.lean
Proposition 3.29 bounds the one-sided difference of finite values on an open ball
using affine growth of the subgradient norms. When the subdifferential is nonempty
at each point of the ball, the same constant gives a Lipschitz estimate. -/
#check (@_root_.WithTopConvexAnalysis.sub_le_mul_norm_of_subgradient_bound_on_ball :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {xStar x y g : E} {ρ μ γ : ℝ},
    0 ≤ μ →
    Metric.ball xStar ρ ⊆ dom f →
    (∀ ⦃z s : E⦄, z ∈ Metric.ball xStar ρ → s ∈ ∂ f(z) → ‖s‖ ≤ μ * ‖z‖ + γ) →
    x ∈ Metric.ball xStar ρ → y ∈ Metric.ball xStar ρ → g ∈ ∂ f(y) →
    withTopRealPart f y - withTopRealPart f x ≤
      (μ * ‖xStar‖ + μ * ρ + γ) * ‖y - x‖)

#check (@_root_.WithTopConvexAnalysis.lipschitzOnWith_of_subgradient_bound_on_ball :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → WithTop ℝ} {xStar : E} {ρ μ γ : ℝ},
    0 ≤ μ →
    (∀ y ∈ Metric.ball xStar ρ, (∂ f(y)).Nonempty) →
    (∀ ⦃y g : E⦄, y ∈ Metric.ball xStar ρ → g ∈ ∂ f(y) → ‖g‖ ≤ μ * ‖y‖ + γ) →
    LipschitzOnWith (Real.toNNReal (μ * ‖xStar‖ + μ * ρ + γ))
      (withTopRealPart f) (Metric.ball xStar ρ))
