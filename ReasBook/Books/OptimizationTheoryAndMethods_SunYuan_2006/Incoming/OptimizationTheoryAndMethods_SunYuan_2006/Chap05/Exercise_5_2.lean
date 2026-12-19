/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.InnerProductSpace.PiL2
import SunYuanOptimizationTheoryMethods.Chapter04.Exercise_4_3
import ReasLib.Optimization.Problems.PowellSingular
import SunYuanOptimizationTheoryMethods.Appendix.Valleys
import SunYuanOptimizationTheoryMethods.Chapter05.Exercise_5_2

/- Exercise 5.2 asks for BFGS on Problems 1.2 and 1.4.
The exact minima below give the reference values for the requested numerical runs.
In (1.2), all consecutive pairs enter the sum. -/
#check @SunYuan.TestFunctions.p12_optimal
#check @SunYuan.TestFunctions.p14_optimal
#check @Rosenbrock.chain
#check @Rosenbrock.chain_minimizer_iff

-- The disjoint-pair benchmark has a different value already at the origin in dimension four.
-- Keep the older signatures for existing callers.
#check Rosenbrock.chain_ne_paired
#check (_root_.powellSingularFunction : EuclideanSpace ℝ (Fin 4) → ℝ)
#check (_root_.extendedRosenbrockFunction : (n : ℕ) → EuclideanSpace ℝ (Fin n × Fin 2) → ℝ)
#check SunYuan.TestFunctions.Runs.exercise_5_2_endpoints
