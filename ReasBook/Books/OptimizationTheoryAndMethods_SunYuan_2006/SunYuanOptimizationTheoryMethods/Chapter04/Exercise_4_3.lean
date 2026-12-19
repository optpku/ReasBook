/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SunYuanOptimizationTheoryMethods.Chapter03.Exercise_3_4
import ReasLib.Optimization.Problems.Rosenbrock
import SunYuanOptimizationTheoryMethods.Appendix.Valleys
import SunYuanOptimizationTheoryMethods.Computations.Endpoints

/- Exercise 4.3 asks for Fletcher–Reeves on Problem 1.1 and Polak–Ribiere–Polyak on 1.2.
The exact minima below give the reference values for the requested numerical runs.
In (1.2), all consecutive pairs enter the sum. -/
#check @SunYuan.TestFunctions.p11_optimal
#check @SunYuan.TestFunctions.p12_optimal
#check @Rosenbrock.chain
#check @Rosenbrock.chain_minimizer_iff

-- The disjoint-pair benchmark has a different value already at the origin in dimension four.
-- Keep the older signatures for existing callers.
#check Rosenbrock.chain_ne_paired
#check @_root_.extendedRosenbrockFunction
#check rosenbrockFunction
#check extendedRosenbrockFunction

namespace SunYuan.TestFunctions.Runs

/-- Endpoint accuracy for the numerical runs of Exercise 4.3.
The method, stopping test and trial steps are recorded by tools/benchmark.py. -/
theorem exercise_4_3_endpoints :
    Near p11 fr_p11_2 ∧
    Near (p12 3) prp_p12_4 ∧
    Near (p12 9) prp_p12_10 :=
  ⟨fr_p11_2_near,
   prp_p12_4_near,
   prp_p12_10_near⟩

end SunYuan.TestFunctions.Runs
