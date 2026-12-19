/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import ReasLib.Optimization.Algorithms.GradientDescent.SufficientDecrease

open scoped BigOperators Gradient MinGradientNormAlongIterates

universe u

/- The textbook quantity `g_N^*` is the least gradient norm along the gradient-method trajectory
over the inclusive window from `0` through `N`. The descent inequality is the only step-rule
input to the bounds below. The exact optimal value is represented by `IsGLB`, which does not
require attainment, and the companion estimates allow any objective lower bound. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Theorem_1_6_8.lean
Sufficient decrease gives a telescoping estimate for squared gradient norms and bounds the
objective drop by the initial gap to the exact infimum. Both source names
`squared_gradient_norm_sum_le_and_value_gap_le` and
`squared_gradient_norm_sum_le_and_value_gap_le_of_isGLB` refer to this same statement. -/
#check (_root_.GradientDescent.sum_grad_norm_sq_le_gap_of_isGLB :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L ω fStar : ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ) ≤
          f (gradientMethod stepSize f x0 k) - f (gradientMethod stepSize f x0 (k + 1)))
    (hfStar : IsGLB (Set.range f) fStar)
    (N : ℕ),
    ((ω / L) * ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ)) ≤
        f x0 - f (gradientMethod stepSize f x0 (N + 1)) ∧
      f x0 - f (gradientMethod stepSize f x0 (N + 1)) ≤ f x0 - fStar)

#check (_root_.GradientDescent.sum_grad_norm_sq_le_gap_of_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L ω : ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    {fLower : ℝ}
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ) ≤
          f (gradientMethod stepSize f x0 k) - f (gradientMethod stepSize f x0 (k + 1)))
    (hfLower : fLower ∈ lowerBounds (Set.range f))
    (N : ℕ),
    ((ω / L) * ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ)) ≤
        f x0 - f (gradientMethod stepSize f x0 (N + 1)) ∧
      f x0 - f (gradientMethod stepSize f x0 (N + 1)) ≤ f x0 - fLower)

#check (_root_.GradientDescent.tendsto_gradient_zero_of_sufficient_decrease :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L ω : ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    (hL : 0 < L) (hω : 0 < ω)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ) ≤
          f (gradientMethod stepSize f x0 k) - f (gradientMethod stepSize f x0 (k + 1)))
    (hbelow : BddBelow (Set.range f)),
    Filter.Tendsto (fun k : ℕ ↦ ∇ f (gradientMethod stepSize f x0 k)) Filter.atTop (nhds 0))

#check (_root_.GradientDescent.min_grad_norm_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    (N : ℕ),
    0 ≤ g[f; gradientMethod stepSize f x0; 0, N | Nat.zero_le N])

#check (_root_.GradientDescent.mul_min_grad_norm_sq_le_sum :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    (N : ℕ),
    ((N + 1 : ℝ) * g[f; gradientMethod stepSize f x0; 0, N | Nat.zero_le N] ^ (2 : ℕ)) ≤
      ∑ k ∈ Finset.range (N + 1), ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ))

#check (_root_.GradientDescent.min_grad_norm_le_sqrt_of_lower_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L ω : ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    {fLower : ℝ}
    (hL : 0 < L) (hω : 0 < ω)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ) ≤
          f (gradientMethod stepSize f x0 k) - f (gradientMethod stepSize f x0 (k + 1)))
    (hfLower : fLower ∈ lowerBounds (Set.range f))
    (N : ℕ),
    g[f; gradientMethod stepSize f x0; 0, N | Nat.zero_le N] ≤
      Real.sqrt ((L * (f x0 - fLower)) / (ω * (N + 1 : ℝ))))

#check (_root_.GradientDescent.min_grad_norm_le_sqrt_of_isGLB :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {L ω fStar : ℝ} (stepSize : ℕ → ℝ) (x0 : E)
    (hfStar : IsGLB (Set.range f) fStar)
    (hL : 0 < L) (hω : 0 < ω)
    (hdesc :
      ∀ k : ℕ,
        (ω / L) * ‖∇ f (gradientMethod stepSize f x0 k)‖ ^ (2 : ℕ) ≤
          f (gradientMethod stepSize f x0 k) - f (gradientMethod stepSize f x0 (k + 1)))
    (N : ℕ),
    g[f; gradientMethod stepSize f x0; 0, N | Nat.zero_le N] ≤
      Real.sqrt ((L * (f x0 - fStar)) / (ω * (N + 1 : ℝ))))
