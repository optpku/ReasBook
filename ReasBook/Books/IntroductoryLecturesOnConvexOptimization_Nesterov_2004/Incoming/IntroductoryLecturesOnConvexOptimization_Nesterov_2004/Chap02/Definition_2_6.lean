/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5

open scoped Gradient SmoothConvex SeminormDualNorm

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable [FiniteDimensional ℝ E]
variable {p : Seminorm ℝ E} [Seminorm.IsNorm p] {L : NNReal}
variable {Q : Set E} {f : E → ℝ}

/- Definition 2.6 is a source-facing bridge for first-order smooth convex analysis on a feasible
set, measured by a norm and its dual norm.

Primary domain:
* the smooth-convex owner `f ∈ 𝓕[L, p]¹¹(Q)` on a set `Q`

Canonical declarations:
* `ConvexC1On`, the underlying `C¹` convexity predicate on `Q` presented in `Definition_2_4`
* `‖g‖[p,*]`, the dual-norm notation presented in `Definition_2_5`
* `ConvexC1SeminormSmoothOn`, the feasible-set smooth convexity predicate in
  `ReasLib.Analysis.Convex.SeminormSmooth`
* `ConvexC1SeminormSmoothOn.dualNorm_gradient_sub_le`, the gradient estimate in the same module

Best owner abstraction:
* source-facing: `f ∈ 𝓕[L, p]¹¹(Q)`
* core/canonical: `ConvexC1SeminormSmoothOn p L Q f`
* bridge/view: the owner projection lemmas `.convexC1On`, `.contDiffOn`, `.convexOn`, and
  `.dualNorm_gradient_sub_le`

Primitive data:
* the feasible set `Q`
* the objective `f`
* the seminorm `p`
* the smoothness constant `L`
* the owner predicate `ConvexC1SeminormSmoothOn p L Q f`

Derived API:
* `ConvexC1SeminormSmoothOn.convexC1On`
* `ConvexC1SeminormSmoothOn.contDiffOn`
* `ConvexC1SeminormSmoothOn.convexOn`
* `ConvexC1SeminormSmoothOn.hasGradientAt`
* `ConvexC1SeminormSmoothOn.dualNorm_gradient_sub_le`

Source/core/bridge triage:
* source-facing: the textbook class `f ∈ 𝓕[L, p]¹¹(Q)`
* core/canonical: `ConvexC1SeminormSmoothOn p L Q f`
* bridge/view: the owner projections and the displayed estimate
  `‖∇ f x - ∇ f y‖[p,*] ≤ (L : ℝ) * p (x - y)`

The chapter import `Theorem_2_5` provides access to the canonical ReasLib predicate and its
projections. The membership equivalence below displays the defining conjunction. -/

section

variable (p) (L) (Q) (f)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Definition_2_6.lean
Definition 2.6: a function on `Q` belongs to the smooth-convex class exactly when
`f ∈ 𝓕[L, p]¹¹(Q)`, whose defining gradient clause is
`‖∇ f x - ∇ f y‖[p,*] ≤ (L : ℝ) * p (x - y)` together with the ambient gradient witness
`HasGradientAt f (∇ f x) x` on `Q`. -/
#check (_root_.mem_F11On_iff :
  f ∈ 𝓕[L, p]¹¹(Q) ↔ ConvexC1On Q f ∧
    (∀ ⦃x : E⦄, x ∈ Q → HasGradientAt f (∇ f x) x) ∧
    (∀ ⦃x : E⦄, x ∈ Q → ∀ ⦃y : E⦄, y ∈ Q →
      ‖∇ f x - ∇ f y‖[p,*] ≤ (L : ℝ) * p (x - y)))

#check (_root_.ConvexC1SeminormSmoothOn :
  ∀ (p : Seminorm ℝ E) [Seminorm.IsNorm p], NNReal → Set E → (E → ℝ) → Prop)

/- The owner predicate exposes its `C¹` convexity and smoothness projections canonically. -/
#check (_root_.ConvexC1SeminormSmoothOn.convexC1On :
  ConvexC1SeminormSmoothOn p L Q f → ConvexC1On Q f)

#check (_root_.ConvexC1SeminormSmoothOn.contDiffOn :
  ConvexC1SeminormSmoothOn p L Q f → ContDiffOn ℝ 1 f Q)

#check (_root_.ConvexC1SeminormSmoothOn.convexOn :
  ConvexC1SeminormSmoothOn p L Q f → ConvexOn ℝ Q f)

#check (_root_.ConvexC1SeminormSmoothOn.hasGradientAt :
  ConvexC1SeminormSmoothOn p L Q f → ∀ {x : E}, x ∈ Q → HasGradientAt f (∇ f x) x)

/- The canonical predicate gives the dual-norm gradient estimate for two feasible points. -/
#check (_root_.ConvexC1SeminormSmoothOn.dualNorm_gradient_sub_le :
  ConvexC1SeminormSmoothOn p L Q f → ∀ {x y : E}, x ∈ Q → y ∈ Q →
    ‖∇ f x - ∇ f y‖[p,*] ≤ (L : ℝ) * p (x - y))

end
