/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Lemma_11_5_4
import ReasLib.Optimization.EqualityConstrained.QuarteringSearch.Problem

noncomputable section

section Chapter11Theorem1155Comparison

variable {n m : ℕ}

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.toLinearEqualityConstrainedProblem

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.toLinearEqualityConstrainedProblem_feasibleSet_eq

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.mem_toLinearEqualityConstrainedProblem_iff

end Chapter11Theorem1155Comparison
