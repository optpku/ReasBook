/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter02.Algorithm_2_5_2
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import ReasLib.Optimization.LineSearch.ArmijoDecrease

open scoped Gradient

section Theorem258

variable {Point : Type} [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]
  [CompleteSpace Point]

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/Theorem_2_5_8.lean

Chapter02 Theorem 2.5.8: in the inexact line-search setting, if `αk` satisfies the
sufficient-decrease condition `(2.5.3)` along a descent direction `dk`, formalized as
`armijoBacktrackingAccepts f ρ xk (∇ f xk) dk αk`, `ρ ∈ (0, 1 / 2)`, `f` is globally `C²`,
`∇ f` satisfies the uniform-convexity lower bound `(2.5.27)` with constant `η > 0`, and the
Hessian quadratic form of `f`, written via the canonical owner `iteratedFDeriv ℝ 2 f`,
satisfies the two-sided bounds `(2.5.28)` with `0 < m < M`, then the achieved decrease is
bounded below by `(ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖^2`, which is `(2.5.29)`. -/
#check (_root_.LineSearch.armijo_decrease_of_gradientStrongMonotone :
  ∀ (f : Point → ℝ) (xk dk : Point) (αk ρ η m M : ℝ)
    (hρ_pos : 0 < ρ)
    (hρ_lt_half : ρ < (1 / 2 : ℝ))
    (hη_pos : 0 < η)
    (hm_pos : 0 < m)
    (hm_lt_M : m < M)
    (hContDiff : ContDiff ℝ 2 f)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_armijo :
      armijoBacktrackingAccepts f ρ xk (∇ f xk) dk αk)
    (h_gradientStrongMonotone :
      ∀ y z : Point,
        inner ℝ (y - z) (∇ f y - ∇ f z) ≥ η * ‖y - z‖ ^ 2)
    (h_hessianBounds :
      ∀ x y : Point,
        m * ‖y‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![y, y] ∧
          (iteratedFDeriv ℝ 2 f x) ![y, y] ≤ M * ‖y‖ ^ 2),
    f xk - f (xk + αk • dk) ≥
      (ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2)

/- Canonical strong-convexity form of Chapter02 Theorem 2.5.8 with the global `C²`
regularity needed for the gradient and Hessian operators to represent the genuine first-
and second-order data of `f`. On the whole space, strong convexity gives the gradient
strong-monotonicity inequality used in the decrease estimate. -/
#check (_root_.LineSearch.armijo_decrease_of_strongConvex :
  ∀ (f : Point → ℝ) (xk dk : Point) (αk ρ η m M : ℝ)
    (hρ_pos : 0 < ρ)
    (hρ_lt_half : ρ < (1 / 2 : ℝ))
    (hη_pos : 0 < η)
    (hm_pos : 0 < m)
    (hm_lt_M : m < M)
    (hContDiff : ContDiff ℝ 2 f)
    (h_descent : inner ℝ (∇ f xk) dk < 0)
    (h_armijo :
      armijoBacktrackingAccepts f ρ xk (∇ f xk) dk αk)
    (hStrong : StrongConvexOn Set.univ η f)
    (h_hessianBounds :
      ∀ x y : Point,
        m * ‖y‖ ^ 2 ≤ (iteratedFDeriv ℝ 2 f x) ![y, y] ∧
          (iteratedFDeriv ℝ 2 f x) ![y, y] ≤ M * ‖y‖ ^ 2),
    f xk - f (xk + αk • dk) ≥
      (ρ * η / (1 + Real.sqrt (M / m))) * ‖αk • dk‖ ^ 2)

end Theorem258
