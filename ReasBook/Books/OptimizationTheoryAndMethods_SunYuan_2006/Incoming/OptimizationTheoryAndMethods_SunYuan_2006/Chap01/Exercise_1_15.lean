/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.StdSimplex

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_15.lean
The convex hull of the origin and the two coordinate unit vectors, with coordinates
`(0, 0)`, `(1, 0)`, and `(0, 1)`, is the closed triangle of points with nonnegative
coordinates whose sum is at most one. -/
#check (_root_.EuclideanSpace.convexHull_zero_unitBasis_fin_two :
  convexHull ℝ
      (Set.insert (0 : EuclideanSpace ℝ (Fin 2))
        (Set.range (fun i : Fin 2 ↦ EuclideanSpace.single i (1 : ℝ)))) =
    {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1})
