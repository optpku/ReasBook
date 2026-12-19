/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_2_1
import ReasLib.Optimization.Optimality.FeasibleSteepestDescent

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Definition_11_1_7.lean
Chapter11 Definition 11.1.7: a vector `d` is a feasible steepest descent direction at `x`
when `f` is differentiable at `x`, `d ≠ 0`, `d` belongs to the closure of the Chapter 8 feasible
direction set `FD(x, X)`, and its normalized gradient pairing is minimal among all feasible
directions in `FD(x, X)`.
-/
#check (_root_.is_feasible_steepest_descent_direction :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Set E → E → Prop)

#check (_root_.normalized_gradient_pairing :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → ℝ)

#check (_root_.normalized_gradient_pairing_eq :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x d : E),
    normalized_gradient_pairing f x d = inner ℝ d (gradient f x) / ‖d‖)

#check (_root_.is_feasible_steepest_descent_direction_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x d : E) (X : Set E),
    is_feasible_steepest_descent_direction f x X d ↔
      d ≠ 0 ∧ DifferentiableAt ℝ f x ∧ d ∈ closure (feasibleDirections x X) ∧
        ∀ d' ∈ feasibleDirections x X,
          normalized_gradient_pairing f x d ≤ normalized_gradient_pairing f x d')

#check (_root_.is_feasible_steepest_descent_direction.ne_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x d : E} {X : Set E},
    is_feasible_steepest_descent_direction f x X d → d ≠ 0)

#check (_root_.is_feasible_steepest_descent_direction.mem_base :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x d : E} {X : Set E},
    is_feasible_steepest_descent_direction f x X d → x ∈ X)

#check (_root_.is_feasible_steepest_descent_direction.le_normalized_gradient_pairing :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x d d' : E} {X : Set E},
    is_feasible_steepest_descent_direction f x X d → d' ∈ feasibleDirections x X →
      normalized_gradient_pairing f x d ≤ normalized_gradient_pairing f x d')
