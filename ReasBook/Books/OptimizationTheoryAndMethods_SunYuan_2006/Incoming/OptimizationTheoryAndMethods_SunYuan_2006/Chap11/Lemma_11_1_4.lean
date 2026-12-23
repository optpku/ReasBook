/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Optimality.FeasibleDirection
import ReasLib.Analysis.Convex.FirstOrder.Gradient
import ReasLib.Optimization.LineSearch.FeasibleStep

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- The chord from `x` to a distinct feasible point `y` gives a feasible direction
along the full segment in a convex set. -/
#check (_root_.Convex.isFeasibleDirectionAt_sub :
  ∀ {x y : E} {X : Set E}, x ∈ X → y ∈ X → y ≠ x → Convex ℝ X →
    IsFeasibleDirectionAt X x (y - x))

/- A strictly better feasible point yields a negative gradient pairing with
the chord from `x` to that point. -/
#check (_root_.ConvexOn.inner_sub_gradient_lt_zero_of_lt :
  ∀ (f : E → ℝ) {x y : E} {X : Set E}, x ∈ X → y ∈ X → ConvexOn ℝ X f →
    DifferentiableAt ℝ f x → f y < f x → inner ℝ (y - x) (gradient f x) < 0)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Lemma_11_1_4.lean
At a feasible point of a convex set, a convex objective differentiable there admits
a feasible descent direction exactly when the point fails to minimize the objective.
A descent direction gives an improving feasible step, and a strictly better feasible
point gives a descending chord. -/
#check (_root_.LineSearch.exists_feasibleGradientDescent_iff_not_isMinOn :
  ∀ (f : E → ℝ) {x : E} {X : Set E}, x ∈ X → Convex ℝ X → ConvexOn ℝ X f →
    DifferentiableAt ℝ f x →
      ((∃ d, LineSearch.IsFeasibleGradientDescent f x X d) ↔ ¬ IsMinOn f X x))

/- The set of feasible descent directions has a point exactly when the
feasible-descent predicate holds for some direction. -/
#check (_root_.LineSearch.exists_mem_feasibleDescentDirections_iff_not_isMinOn :
  ∀ (f : E → ℝ) {x : E} {X : Set E}, x ∈ X → Convex ℝ X → ConvexOn ℝ X f →
    DifferentiableAt ℝ f x →
      ((∃ d, d ∈ LineSearch.feasibleDescentDirections f x X) ↔ ¬ IsMinOn f X x))

end
