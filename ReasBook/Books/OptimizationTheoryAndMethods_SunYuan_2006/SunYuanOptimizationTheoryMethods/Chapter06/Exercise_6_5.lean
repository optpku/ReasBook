/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter03.Exercise_3_4
import SunYuanOptimizationTheoryMethods.Computations.Endpoints

/- Exercise 6.5 uses the trust-region Newton method on the two-dimensional valley. -/
#check rosenbrockFunction

namespace SunYuan.TestFunctions.Runs

/-- Endpoint accuracy for the numerical runs of Exercise 6.5.
The method, stopping test and trial steps are recorded by tools/benchmark.py. -/
theorem exercise_6_5_endpoints :
    Near p11 tr_newton_p11_2 :=
  tr_newton_p11_2_near

end SunYuan.TestFunctions.Runs
