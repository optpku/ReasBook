/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Problems.Rosenbrock
import SunYuanOptimizationTheoryMethods.Chapter03.Exercise_3_4

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Exercise_3_4.lean
The reference point `(1, 1)` minimizes the standard Rosenbrock objective over `ℝ²`.
The setup uses the initial point `(-6 / 5, 1)`. The extended Rosenbrock function
in Chapter 4 and the constrained problem in Chapter 12 use the same benchmark.
-/
#check (_root_.rosenbrockFunction_isMinOn :
  IsMinOn rosenbrockFunction Set.univ rosenbrockMinimizer)

#check (_root_.rosenbrockPoint : Type)
#check (_root_.rosenbrockFunction : rosenbrockPoint → ℝ)
#check (_root_.rosenbrockInitialPoint : rosenbrockPoint)
#check (_root_.rosenbrockMinimizer : rosenbrockPoint)
#check (_root_.rosenbrockFunction_nonneg : ∀ x : rosenbrockPoint, 0 ≤ rosenbrockFunction x)
#check (_root_.rosenbrockMinimizer_apply_zero : rosenbrockMinimizer 0 = 1)
#check (_root_.rosenbrockMinimizer_apply_one : rosenbrockMinimizer 1 = 1)
#check (_root_.rosenbrockFunction_minimizer_eq_zero :
  rosenbrockFunction rosenbrockMinimizer = 0)
#check SunYuan.TestFunctions.Runs.exercise_3_4_endpoints
#check SunYuan.RosenbrockRuns.steepest
#check SunYuan.RosenbrockRuns.newton
#check SunYuan.RosenbrockRuns.newton_six
