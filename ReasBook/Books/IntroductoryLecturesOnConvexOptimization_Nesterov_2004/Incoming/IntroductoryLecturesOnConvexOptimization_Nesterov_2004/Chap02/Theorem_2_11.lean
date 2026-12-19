/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import ReasLib.Analysis.Convex.StrongConvex.DualNorm

open scoped Gradient SeminormDualNorm

universe u

/- Strong convexity on the whole space with respect to `p` forces the gradient pairing to
dominate `μ` times the squared `p`-distance at differentiability points in a complete space. -/
#check (_root_.StrongConvexOnWith.mul_seminorm_sub_sq_le_inner_gradient_sub :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} {μ : ℝ} {f : E → ℝ},
    StrongConvexOnWith p μ Set.univ f →
    ∀ (x y : E), DifferentiableAt ℝ f x → DifferentiableAt ℝ f y →
      μ * (p (x - y)) ^ 2 ≤ inner ℝ (∇ f x - ∇ f y) (x - y))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_11.lean
Theorem 2.11 (1). For a whole-space `μ`-strongly convex function differentiable at `x` and `y`,
its value at `y` is at most the tangent model at `x` plus the squared dual norm of the
gradient difference divided by `2 * μ`. -/
#check (_root_.StrongConvexOnWith.le_tangent_add_dualNorm_gradient_sub_sq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {f : E → ℝ},
    StrongConvexOnWith p μ Set.univ f →
    ∀ (x y : E), DifferentiableAt ℝ f x → DifferentiableAt ℝ f y →
      let grad := @gradient ℝ E _ _ _ (FiniteDimensional.complete ℝ E) f
      f y ≤ f x + inner ℝ (grad x) (y - x) + (1 / (2 * μ)) * ‖grad x - grad y‖[p,*] ^ 2)

/- Theorem 2.11 (2). The gradient pairing is at most `μ⁻¹` times the squared dual norm of
the gradient difference. -/
#check (_root_.StrongConvexOnWith.inner_gradient_sub_le_dualNorm_gradient_sub_sq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {f : E → ℝ},
    StrongConvexOnWith p μ Set.univ f →
    ∀ (x y : E), DifferentiableAt ℝ f x → DifferentiableAt ℝ f y →
      let grad := @gradient ℝ E _ _ _ (FiniteDimensional.complete ℝ E) f
      inner ℝ (grad x - grad y) (x - y) ≤ (1 / μ) * ‖grad x - grad y‖[p,*] ^ 2)

/- Theorem 2.11 (3). The dual norm of the gradient difference dominates `μ` times the
primal norm of the displacement. -/
#check (_root_.StrongConvexOnWith.mul_seminorm_sub_le_dualNorm_gradient_sub :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : Seminorm ℝ E} [Seminorm.IsNorm p] {μ : ℝ} {f : E → ℝ},
    StrongConvexOnWith p μ Set.univ f →
    ∀ (x y : E), DifferentiableAt ℝ f x → DifferentiableAt ℝ f y →
      let grad := @gradient ℝ E _ _ _ (FiniteDimensional.complete ℝ E) f
      μ * p (x - y) ≤ ‖grad x - grad y‖[p,*])
