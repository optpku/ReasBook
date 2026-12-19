/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.AffineModel
import ReasLib.Analysis.Convex.QuadraticRegularization
import ReasLib.Analysis.Convex.GradientModel

noncomputable section

open scoped Gradient

universe u

/- The quadratic regularization of `f` centered at `x0` with parameter `δ`. -/
#check (_root_.quadraticallyRegularizedObjective :
  ∀ {E : Type u} [NormedAddCommGroup E], (E → ℝ) → ℝ → E → E → ℝ)

/- Evaluating the quadratic regularization recovers the centered squared-distance penalty. -/
#check (_root_.quadraticallyRegularizedObjective_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] (f : E → ℝ) (δ : ℝ) (x0 x : E),
    quadraticallyRegularizedObjective f δ x0 x =
      f x + (δ / 2) * ‖x - x0‖ ^ (2 : ℕ))

/- The centered quadratic regularization with zero base objective is `δ`-strongly convex on the
whole space. -/
#check (_root_.quadraticallyRegularizedObjective_zero_strongConvexOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x0 : E) (δ : ℝ),
    StrongConvexOn Set.univ δ (quadraticallyRegularizedObjective (fun _ : E ↦ 0) δ x0))

/- The affine model of `f` at `x` with an explicit first-order field `g`. -/
#check (_root_.affineModelAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E], (E → ℝ) → (E → E) → E → E → ℝ)

/- Evaluating `affineModelAt f g x` recovers the displayed affine formula. -/
#check (_root_.affineModelAt_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : E → ℝ) (g : E → E) (x y : E),
    affineModelAt f g x y = f x + inner ℝ (g x) (y - x))

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The first-order Taylor model of `f` at `x`, written with the totalized Chapter 1 gradient
`∇ f x`. -/
abbrev firstOrderTaylorModelAt (f : E → ℝ) (x : E) : E → ℝ :=
  ReasLib.Analysis.Convex.gradientAffineModel f x

end

#check (_root_.ReasLib.Analysis.Convex.gradientAffineModel :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → ℝ)

/- Evaluating `firstOrderTaylorModelAt f x` recovers the displayed affine formula. -/
#check (_root_.firstOrderTaylorModelAt_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x y : E),
    firstOrderTaylorModelAt f x y = f x + inner ℝ (∇ f x) (y - x))

/- The first-order Taylor model is convex on every convex set. -/
#check (_root_.firstOrderTaylorModelAt_convexOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Set E), Convex ℝ s → ∀ (f : E → ℝ) (xBar : E),
    ConvexOn ℝ s (firstOrderTaylorModelAt f xBar))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/FirstOrderTaylorModel.lean
Completing the square rewrites the quadratically regularized first-order model at `xBar` as a
constant plus a squared-distance term from the explicit gradient step. -/
#check (_root_.gradient_quadratic_model_eq_completedSquare :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xBar x : E) {γ : ℝ}, γ ≠ 0 →
    quadraticallyRegularizedObjective (firstOrderTaylorModelAt f xBar) γ xBar x =
      f xBar + (γ / 2) * ‖x - (xBar - γ⁻¹ • ∇ f xBar)‖ ^ (2 : ℕ) -
        (1 / (2 * γ)) * ‖∇ f xBar‖ ^ (2 : ℕ))
