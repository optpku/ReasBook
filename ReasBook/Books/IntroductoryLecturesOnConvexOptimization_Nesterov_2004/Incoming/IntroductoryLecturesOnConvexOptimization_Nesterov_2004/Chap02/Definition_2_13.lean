/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_29
import ReasLib.Analysis.Convex.StrongConvex.FirstOrder

open scoped Gradient StrongConvex

noncomputable section

universe u

/- Definition 2.13 lies in the whole-space strong-convexity domain over a real vector space with
an arbitrary seminorm.

The strong-convexity predicate and its minimizer-to-growth theorem live in
`ReasLib.Analysis.Convex.StrongConvex.Seminorm` and are also checked in `Definition_2_14`.
The first-order minimizer criterion for convex functions is checked in `Theorem_2_29`.
The equivalence between `HasGradientAt f 0 xStar` and the textbook equation `∇ f xStar = 0`
for differentiable functions is checked in `Definition_1_4_15`.

Source/core/bridge triage:
* source-facing: Definition 2.13 as the whole-space notion of `μ`-strong convexity with respect
  to the seminorm `p`;
* core/canonical: `StrongConvexOnWith p μ Set.univ f`;
* bridge/view: the stationary-point consequences checked below from the shared first-order owner.

Primitive data:
* the whole-space owner `StrongConvexOnWith p μ Set.univ f`.

Derived API:
* a stationary point is a global minimizer;
* the owner quadratic-growth bound at a stationary point, in both `HasGradientAt` and
  `∇ f xStar = 0` forms;
* the ambient-norm specialization on the source-facing class surface `f ∈ 𝓛^1[μ]`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_13.lean
Definition 2.13 is the textbook whole-space strong-convexity condition with respect to `p`,
given by applying `StrongConvexOnWith p μ Set.univ f`. -/
#check (_root_.StrongConvexOnWith :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E],
    Seminorm ℝ E → ℝ → Set E → (E → ℝ) → Prop)

#check (_root_.StrongConvexOnWith.isMinOn_of_hasGradientAt_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOnWith p μ Set.univ f) {xStar : E},
    HasGradientAt f 0 xStar → IsMinOn f Set.univ xStar)

#check (_root_.StrongConvexOnWith.quadratic_growth_of_hasGradientAt_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOnWith p μ Set.univ f) {xStar x : E},
    HasGradientAt f 0 xStar → f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ))

#check (_root_.StrongConvexOnWith.quadratic_growth_of_gradient_eq_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : Seminorm ℝ E} {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOnWith p μ Set.univ f) {xStar x : E},
    DifferentiableAt ℝ f xStar → ∇ f xStar = 0 →
      f x ≥ f xStar + (μ / 2) * (p (x - xStar)) ^ (2 : ℕ))

#check (_root_.StrongConvexOnWith.norm_quadratic_growth_of_gradient_eq_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {f : E → ℝ} (hf : f ∈ 𝓛^1[μ]) {xStar x : E},
    DifferentiableAt ℝ f xStar → ∇ f xStar = 0 →
      f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ))

end
