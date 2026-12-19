/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_6_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_6_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_6_4
import ReasLib.Optimization.Algorithms.GradientDescent.SufficientDecrease

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Proposition_1_6_7.lean
Proposition 1.6.7 (1). For a C¹ objective with L-Lipschitz gradient, the constant
step h gives the objective-drop coefficient h(1 − Lh/2). Specializing E to
EuclideanSpace ℝ (Fin n) recovers the textbook setting. -/
#check (_root_.GradientDescent.value_drop_ge_of_const_step :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} (h : ℝ)
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (k : ℕ),
    f (gradient_method f (fun _ ↦ h) x0 k) -
      f (gradient_method f (fun _ ↦ h) x0 (k + 1)) ≥
      (h * (1 - ((L : ℝ) * h) / 2)) * ‖∇ f (gradient_method f (fun _ ↦ h) x0 k)‖ ^ (2 : ℕ))

/- For 0 < h < 2/L, the choice ω = Lh(1 − Lh/2) gives the uniform sufficient-decrease
form used in Theorem 1.6.8. -/
#check (_root_.GradientDescent.exists_sufficient_decrease_of_const_step :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} (h : ℝ)
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (_ : 0 < h)
      (_ : h < 2 / (L : ℝ)),
    ∃ ω > 0, ∀ k : ℕ,
      (ω / (L : ℝ)) * ‖∇ f (gradient_method f (fun _ ↦ h) x0 k)‖ ^ (2 : ℕ) ≤
        f (gradient_method f (fun _ ↦ h) x0 k) -
          f (gradient_method f (fun _ ↦ h) x0 (k + 1)))

/- Proposition 1.6.7 (1), specialized to the constant step h = 2α/L, with coefficient
(2/L)α(1 − α). -/
#check (_root_.GradientDescent.value_drop_ge_of_scaled_inv_step :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} {α : ℝ}
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (k : ℕ),
    f (gradient_method f (fun _ ↦ (2 * α) / (L : ℝ)) x0 k) -
      f (gradient_method f (fun _ ↦ (2 * α) / (L : ℝ)) x0 (k + 1)) ≥
      (((2 : ℝ) / (L : ℝ)) * α * (1 - α)) *
        ‖∇ f (gradient_method f (fun _ ↦ (2 * α) / (L : ℝ)) x0 k)‖ ^ (2 : ℕ))

/- Proposition 1.6.7 (2). Exact line search minimizes along the negative-gradient ray
over nonnegative steps. Comparing to the trial 1/L gives the coefficient 1/(2L). -/
#check (_root_.GradientDescent.value_drop_ge_of_exact_line_search :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} {stepSize : ℕ → ℝ}
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (_ : SatisfiesExactLineSearchAlong f (gradient_method f stepSize x0)
        ((∇ f) ∘ gradient_method f stepSize x0) stepSize)
      (k : ℕ),
    f (gradient_method f stepSize x0 k) -
      f (gradient_method f stepSize x0 (k + 1)) ≥
      (1 / (2 * (L : ℝ))) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ))

/- The uniform sufficient-decrease form for exact line search uses ω = 1/2. -/
#check (_root_.GradientDescent.exists_sufficient_decrease_of_exact_line_search :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} {stepSize : ℕ → ℝ}
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (_ : SatisfiesExactLineSearchAlong f (gradient_method f stepSize x0)
        ((∇ f) ∘ gradient_method f stepSize x0) stepSize),
    ∃ ω > 0, ∀ k : ℕ,
      (ω / (L : ℝ)) * ‖∇ f (gradient_method f stepSize x0 k)‖ ^ (2 : ℕ) ≤
        f (gradient_method f stepSize x0 k) -
          f (gradient_method f stepSize x0 (k + 1)))

/-- At a nonstationary iterate of the geometric Armijo schedule, the accepted step
is at least `(2 / L) * (1 - β)`. -/
theorem armijo_stepsize_lower_bound_of_nonzero_gradient
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ} {x0 : E} {α β : ℝ} (armijoIndex : ℕ → ℕ)
    (hf : ContDiff ℝ 1 f)
    (hgrad : LipschitzWith L (∇ f))
    (hArmijo : SatisfiesArmijoRule f (fun k ↦ β ^ armijoIndex k) x0 α β)
    (k : ℕ)
    (hgradk : ∇ f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k) ≠ 0) :
    (((2 : ℝ) / (L : ℝ)) * (1 - β)) ≤ β ^ armijoIndex k :=
  GradientDescent.step_lower_bound_of_armijo hf hgrad hArmijo k hgradk

/- Proposition 1.6.7 (3). The steps are β to the accepted exponent, and the statement
records strict rejection of every smaller exponent. The upper Armijo comparison
and the one-step descent estimate bound the accepted step below by (2/L)(1 − β)
away from stationarity. The lower Armijo comparison then gives (2/L)α(1 − β). -/
#check (_root_.GradientDescent.value_drop_ge_of_armijo_backtracking :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} {α β : ℝ} (armijoIndex : ℕ → ℕ)
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (_ : SatisfiesArmijoRule f (fun k ↦ β ^ armijoIndex k) x0 α β)
      (_ :
        ∀ ⦃k j : ℕ⦄, j < armijoIndex k →
          let x := gradient_method f (fun i ↦ β ^ armijoIndex i) x0 k
          f (x - β ^ j • ∇ f x) > f x - α * β ^ j * ‖∇ f x‖ ^ (2 : ℕ))
      (k : ℕ),
    f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k) -
      f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 (k + 1)) ≥
      (((2 : ℝ) / (L : ℝ)) * α * (1 - β)) *
        ‖∇ f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k)‖ ^ (2 : ℕ))

/- The uniform sufficient-decrease form for Armijo backtracking uses ω = 2α(1 − β). -/
#check (_root_.GradientDescent.exists_sufficient_decrease_of_armijo_backtracking :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {L : NNReal} {f : E → ℝ} {x0 : E} {α β : ℝ} (armijoIndex : ℕ → ℕ)
      (_ : ContDiff ℝ 1 f)
      (_ : LipschitzWith L (∇ f))
      (_ : SatisfiesArmijoRule f (fun k ↦ β ^ armijoIndex k) x0 α β)
      (_ :
        ∀ ⦃k j : ℕ⦄, j < armijoIndex k →
          let x := gradient_method f (fun i ↦ β ^ armijoIndex i) x0 k
          f (x - β ^ j • ∇ f x) > f x - α * β ^ j * ‖∇ f x‖ ^ (2 : ℕ)),
    ∃ ω > 0, ∀ k : ℕ,
      (ω / (L : ℝ)) * ‖∇ f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k)‖ ^ (2 : ℕ) ≤
        f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 k) -
          f (gradient_method f (fun k ↦ β ^ armijoIndex k) x0 (k + 1)))
