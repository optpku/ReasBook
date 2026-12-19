/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import ReasLib.Analysis.Convex.StrongConvex
import ReasLib.Optimization.LineSearch.StationaryPoint
import ReasLib.Optimization.LineSearch.ExactDecrease

open scoped Gradient

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Theorem_2_2_9.lean
Exactness means that the parameter is nonnegative and the line-search profile
`t ↦ f (xk + t • dk)` attains its minimum over the entire nonnegative ray at `αk`.
The main form uses strong monotonicity of the gradient. The companion uses strong convexity
on `Set.univ` to obtain that inequality.
-/
#check (@_root_.LineSearch.exact_decrease_of_gradientStrongMonotone :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xk dk : Point) (αk η : ℝ),
    IsExactLineSearchStepOnNonnegativeRay f xk dk αk →
    (∀ x : Point, HasGradientAt f (∇ f x) x) →
    (∀ x z : Point, inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2) →
    f xk - f (xk + αk • dk) ≥ (η / 2) * ‖αk • dk‖ ^ 2)

#check (@_root_.LineSearch.exact_decrease_of_strongConvex :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xk dk : Point) (αk η : ℝ),
    IsExactLineSearchStepOnNonnegativeRay f xk dk αk →
    (∀ x : Point, HasGradientAt f (∇ f x) x) →
    StrongConvexOn Set.univ η f →
    f xk - f (xk + αk • dk) ≥ (η / 2) * ‖αk • dk‖ ^ 2)

#check (@_root_.exactLineSearch_stationary_inner_eq_zero_of_pos :
  ∀ {Point : Type u} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
    (f : Point → ℝ) (xk dk : Point) (αk : ℝ),
    0 < αk →
    IsExactLineSearchStepOnNonnegativeRay f xk dk αk →
    (∀ x : Point, HasGradientAt f (∇ f x) x) →
    inner ℝ (∇ f (xk + αk • dk)) dk = 0)

#check (@_root_.StrongConvexOn.gradientStrongMonotone_univ :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {η : ℝ},
    StrongConvexOn Set.univ η f →
    (∀ x : E, HasGradientAt f (∇ f x) x) →
    ∀ x z : E, inner ℝ (x - z) (∇ f x - ∇ f z) ≥ η * ‖x - z‖ ^ 2)
