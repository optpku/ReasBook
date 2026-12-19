/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_3_1

abbrev sunYuanOptimalSolutionSet {E : Type*} (f : E → ℝ) : Set E :=
  optimalSolutionSet f

alias mem_sunYuanOptimalSolutionSet_iff := mem_optimalSolutionSet_iff
