/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Problems.EllipticSection

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Exercise_8_9.lean
In `EuclideanSpace ℝ (Fin 3)`, the ellipse is defined by `x 0 + x 1 = 1` and
`x 0^2 + 2 * x 1^2 + x 2^2 = 1`. The point `(1 / 3, 2 / 3, 0)` minimizes the squared
distance to the origin on this ellipse, expressed using the minimizer predicate `IsMinOn`.
-/
#check (_root_.EllipticSection.isMinOn_squaredNorm :
  IsMinOn EllipticSection.squaredNorm EllipticSection.feasibleSet EllipticSection.nearestPoint)

#check (_root_.EllipticSection.nearestPoint_mem_feasibleSet :
  EllipticSection.nearestPoint ∈ EllipticSection.feasibleSet)
