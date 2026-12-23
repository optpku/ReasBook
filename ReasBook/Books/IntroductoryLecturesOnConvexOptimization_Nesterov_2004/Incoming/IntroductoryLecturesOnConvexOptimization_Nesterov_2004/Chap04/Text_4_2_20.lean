/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Optimization.SublevelRadius

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_20.lean

Text 4.2.20. For a nonnegative cubic regularization parameter `δ`, the regularized inequality
implies `f x ≤ f x₀` by cubic domination, so `x` belongs to the initial sublevel set
`{y | f y ≤ f x₀}`. Its distance from `x₀` is at most the textbook radius `D` when `D`
is an attained maximum of the distances to `x₀` on that sublevel set.

`CubicObjective` defines the cubic perturbation and proves its domination inequality.
`SublevelRadius` defines the initial-sublevel distance set and proves the radius bounds
using mathlib's `IsGreatest` predicate. The normed additive commutative group formulation
includes the Euclidean setting.
-/
#check (@_root_.norm_sub_le_of_cubicSublevel :
  ∀ {E : Type u} [NormedAddCommGroup E] (f : E → ℝ) (x0 x : E) {δ : ℝ},
    0 ≤ δ → ∀ {D : ℝ},
    IsGreatest (initialSublevelDistanceSet f x0) D →
    cubicallyRegularizedObjective f δ x0 x ≤ f x0 → ‖x - x0‖ ≤ D)
