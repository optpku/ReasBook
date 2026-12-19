/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import ReasLib.Optimization.Constraints.MixedPenalty.Power

/-!
Sun–Yuan, Chapter 10, Definition 10.2-extra-1. The stage objective is
`MixedConstraintProblem.powerPenaltyObjective` and its positive-parameter bundled form
is `MixedPenalty.power`.
-/

#check @_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.powerPenaltyObjective
#check @_root_.ReasLib.Optimization.Constraints.MixedPenalty.power
#check @_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.powerPenaltyObjective_eq_power
