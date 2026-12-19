/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_1
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_extra_1
import ReasLib.Optimization.LineSearch.FeasibleStep

universe u

-- Domain sampling:
-- * primary domain: first-order constrained optimization in a real Hilbert space
-- * owner abstractions inspected:
--   `IsFeasibleDirectionAt`, `feasibleDirections`, `descentDirections`,
--   `IsDescentDirectionAt`
-- * source-facing layer here: the combined notion of a feasible descent direction
-- * primitive data: feasible-direction data from Chapter 8 and descent-direction data from
--   Chapter 1
-- * derived API: feasibility of the base point, differentiability, and the set-valued view

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_1_extra_1.lean
A feasible descent direction is both a feasible direction of `X` at `xk` and a strict
descent direction for `f` at `xk`. The condition is proposition-valued.
-/
#check (_root_.LineSearch.IsFeasibleGradientDescent :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Set E → E → Prop)

/- A feasible descent direction is based at a feasible point. -/
#check (_root_.LineSearch.IsFeasibleGradientDescent.mem_base :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xk d : E} {X : Set E},
    LineSearch.IsFeasibleGradientDescent f xk X d → xk ∈ X)

/- A feasible descent direction guarantees differentiability at its base point. -/
#check (_root_.LineSearch.IsFeasibleGradientDescent.differentiableAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xk d : E} {X : Set E},
    LineSearch.IsFeasibleGradientDescent f xk X d → DifferentiableAt ℝ f xk)

/- A feasible descent direction has strictly negative gradient pairing. -/
#check (_root_.LineSearch.IsFeasibleGradientDescent.descent :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xk d : E} {X : Set E},
    LineSearch.IsFeasibleGradientDescent f xk X d → inner ℝ d (gradient f xk) < 0)

/- The condition is the conjunction of the Chapter 8 feasible-direction condition and the
Chapter 1 descent-direction condition. -/
#check (_root_.LineSearch.isFeasibleGradientDescent_iff_feasible_and_descent :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xk d : E) (X : Set E),
    LineSearch.IsFeasibleGradientDescent f xk X d ↔
      IsFeasibleDirectionAt X xk d ∧ IsDescentDirectionAt f xk d)

/- The direction is nonzero, stays in the feasible set on a closed initial segment of positive
length, and has negative gradient pairing. -/
#check (_root_.LineSearch.isFeasibleGradientDescent_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xk d : E) (X : Set E),
    LineSearch.IsFeasibleGradientDescent f xk X d ↔
      d ≠ 0 ∧
        (∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, xk + t • d ∈ X) ∧
          inner ℝ d (gradient f xk) < 0)

/- The set of feasible descent directions is the intersection of the feasible directions with
the descent directions for the objective at the current iterate. -/
#check (_root_.LineSearch.feasibleDescentDirections :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Set E → Set E)

/- Membership in the set of feasible descent directions is exactly the feasible-descent
condition. -/
#check (_root_.LineSearch.mem_feasibleDescentDirections_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (xk d : E) (X : Set E),
    d ∈ LineSearch.feasibleDescentDirections f xk X ↔
      LineSearch.IsFeasibleGradientDescent f xk X d)

/- Chapter11 Definition 11.1-extra-1: a feasible descent direction yields a positive feasible
step with strictly smaller objective value. -/
#check (_root_.LineSearch.IsFeasibleGradientDescent.exists_feasible_improving_step :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xk d : E} {X : Set E},
    LineSearch.IsFeasibleGradientDescent f xk X d →
      ∃ α : ℝ, α > 0 ∧ xk + α • d ∈ X ∧ f (xk + α • d) < f xk)

/- Membership in the set of feasible descent directions likewise yields a positive feasible
step with strictly smaller objective value. -/
#check (_root_.LineSearch.exists_feasible_improving_step_of_mem_feasibleDescentDirections :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) {xk d : E} {X : Set E},
    d ∈ LineSearch.feasibleDescentDirections f xk X →
      ∃ α : ℝ, α > 0 ∧ xk + α • d ∈ X ∧ f (xk + α • d) < f xk)
