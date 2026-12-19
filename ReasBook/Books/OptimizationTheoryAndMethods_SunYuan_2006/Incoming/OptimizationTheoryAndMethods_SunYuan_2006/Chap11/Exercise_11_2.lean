/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Problems.EllipticSection

/- Chapter 11 Exercise 11.2 is the same nearest-point-on-an-ellipse problem already formalized in
Chapter 8 Exercise 8.9. Both exercises use the shared elliptic section. -/
#check (_root_.EllipticSection.nearestPoint_mem_feasibleSet :
  EllipticSection.nearestPoint ∈ EllipticSection.feasibleSet)

#check (_root_.EllipticSection.isMinOn_squaredNorm :
  IsMinOn EllipticSection.squaredNorm EllipticSection.feasibleSet EllipticSection.nearestPoint)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Exercise_11_2.lean
Every feasible minimizer of the squared distance to the origin is the explicit nearest point
`(1 / 3, 2 / 3, 0)`. Feasibility is a separate hypothesis of the uniqueness statement.
-/
#check (_root_.EllipticSection.eq_nearestPoint_of_mem_of_isMinOn :
  ∀ {p : EuclideanSpace ℝ (Fin 3)}, p ∈ EllipticSection.feasibleSet →
    IsMinOn EllipticSection.squaredNorm EllipticSection.feasibleSet p →
    p = EllipticSection.nearestPoint)
