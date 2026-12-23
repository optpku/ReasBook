/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import Mathlib.Order.Filter.Extr
import ReasLib.Optimization.Applications.TriangleQuadratic

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_2.lean
The inverse penalty method starts at the strictly feasible point `(2, 2)ᵀ`.
The weakly constrained negative quadratic is minimized at `(8, 8)ᵀ`.
-/
#check (_root_.ReasLib.Optimization.TriangleQuadratic.solution_isMinOn_feasibleSet :
  IsMinOn ReasLib.Optimization.TriangleQuadratic.problem.objective
    ReasLib.Optimization.TriangleQuadratic.problem.feasibleSet
    ReasLib.Optimization.TriangleQuadratic.solution)

#check (_root_.ReasLib.Optimization.TriangleQuadratic.solution_mem_feasibleSet :
  ReasLib.Optimization.TriangleQuadratic.solution ∈
    ReasLib.Optimization.TriangleQuadratic.problem.feasibleSet)

#check (_root_.ReasLib.Optimization.TriangleQuadratic.eq_solution_of_isMinOn_feasibleSet :
  ∀ {x : EuclideanSpace ℝ (Fin 2)},
    x ∈ ReasLib.Optimization.TriangleQuadratic.problem.feasibleSet →
    IsMinOn ReasLib.Optimization.TriangleQuadratic.problem.objective
      ReasLib.Optimization.TriangleQuadratic.problem.feasibleSet x →
    x = ReasLib.Optimization.TriangleQuadratic.solution)
