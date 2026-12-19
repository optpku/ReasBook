/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Exercise_4_3
import SunYuanOptimizationTheoryMethods.Appendix.Valleys
import SunYuanOptimizationTheoryMethods.Computations.Endpoints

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

namespace SunYuan.TestFunctions.Runs

/-- Endpoint accuracy for the numerical runs of Exercise 5.1.
The method, stopping test and trial steps are recorded by tools/benchmark.py. -/
theorem exercise_5_1_endpoints :
    Near p11 dfp_p11_2 ∧
    Near (p12 3) dfp_p12_4 ∧
    Near (p12 9) dfp_p12_10 :=
  ⟨dfp_p11_2_near,
   dfp_p12_4_near,
   dfp_p12_10_near⟩

end SunYuan.TestFunctions.Runs
