/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.ExponentialProduct
import ReasLib.Analysis.Convex.TernaryQuadratic

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_18.lean
Part (1). The function `(x₁, x₂) ↦ x₁ * exp (-(x₁ + x₂))` is not convex on ℝ².
-/
#check (_root_.ReasLib.Analysis.Convex.not_convexOn_coordMulExpNegSum :
  ¬ ConvexOn ℝ Set.univ _root_.ReasLib.Analysis.Convex.coordMulExpNegSum)

/- Part (2). The ternary quadratic is convex on ℝ³. -/
#check (_root_.ReasLib.Analysis.Convex.convexOn_ternaryQuadratic :
  ConvexOn ℝ Set.univ _root_.ReasLib.Analysis.Convex.ternaryQuadratic)

#check (_root_.ReasLib.Analysis.Convex.ternaryQuadratic_eq_sum_squares :
  ∀ x : EuclideanSpace ℝ (Fin 3),
    _root_.ReasLib.Analysis.Convex.ternaryQuadratic x =
      (x 0 - x 1 + x 2) ^ (2 : ℕ) + 2 * (x 1 + 2 * x 2) ^ (2 : ℕ))
