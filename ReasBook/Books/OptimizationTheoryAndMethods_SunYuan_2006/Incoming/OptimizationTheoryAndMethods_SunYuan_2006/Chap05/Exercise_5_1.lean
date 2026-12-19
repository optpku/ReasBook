/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter04.Exercise_4_3
import SunYuanOptimizationTheoryMethods.Appendix.Valleys
import SunYuanOptimizationTheoryMethods.Chapter05.Exercise_5_1

/- Exercise 5.1 asks for DFP on Problems 1.1 and 1.2.
The exact minima below give the reference values for the requested numerical runs.
In (1.2), all consecutive pairs enter the sum. -/
#check @SunYuan.TestFunctions.p11_optimal
#check @SunYuan.TestFunctions.p12_optimal
#check @Rosenbrock.chain
#check @Rosenbrock.chain_minimizer_iff

-- The disjoint-pair benchmark has a different value already at the origin in dimension four.
-- Keep the older signatures for existing callers.
#check Rosenbrock.chain_ne_paired
#check rosenbrockFunction
#check extendedRosenbrockFunction
#check SunYuan.TestFunctions.Runs.exercise_5_1_endpoints
