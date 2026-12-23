/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import ReasLib.Analysis.Convex.Optimality

-- Declarations for this item will be appended below by the statement pipeline.

open scoped Gradient

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- Primary domain: first-order convex minimization of differentiable objectives on real inner
product spaces.

Sampled owner-style declarations:
* `IsMinOn f Set.univ xStar` in `Definition_2_1`, the Chapter 2 minimizer owner
* `ConvexOn.lower_tangent_plane` in `Definition_2_2`, the source-faithful first-order support
  inequality for convex functions
* `DifferentiableAt.differentiableWithinAt`, the bridge from ambient differentiability to the
  whole-space within-set derivative needed by `lower_tangent_plane`

Best owner abstraction:
* `ConvexOn ℝ Set.univ f` together with `IsMinOn f Set.univ xStar`

Primitive data:
* the objective `f : E → ℝ`
* the candidate minimizer `xStar : E`
* whole-space convexity of `f`
* pointwise differentiability of `f` at `xStar`
* the stationary-gradient identity `∇ f xStar = 0`

Derived API:
* the textbook pointwise lower bound `∀ x, f xStar ≤ f x`
* the minimizing conclusion `IsMinOn f Set.univ xStar`

Source/core/bridge triage:
* source-facing: Theorem 2.1 for convex objectives with a stationary differentiable point
* core/canonical: `ConvexOn.lower_tangent_plane`
* bridge/view: `isMinOn_univ_iff`, converting the pointwise inequality into `IsMinOn`
-/

/-- A convex function lies above its tangent plane at a differentiable point `xStar`.
When the gradient at `xStar` vanishes, the linear term is zero and `f xStar` bounds
`f x` below for every `x`. -/
lemma convex_stationary_point_pointwise_lower_bound
    {f : E → ℝ} {xStar : E} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_diff : DifferentiableAt ℝ f xStar) (hgrad : ∇ f xStar = 0) :
    ∀ x : E, f xStar ≤ f x := by
  exact isMinOn_univ_iff.mp (hf_conv.isMinOn_univ_of_gradient_eq_zero hf_diff hgrad)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_1.lean
Theorem 2.1. A critical point of a convex function that is differentiable there is a
global minimizer. The supporting tangent plane at that point is constant because the
gradient vanishes. -/
#check (_root_.ConvexOn.isMinOn_univ_of_gradient_eq_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xStar : E},
    ConvexOn ℝ Set.univ f → DifferentiableAt ℝ f xStar → ∇ f xStar = 0 →
      IsMinOn f Set.univ xStar)

end
