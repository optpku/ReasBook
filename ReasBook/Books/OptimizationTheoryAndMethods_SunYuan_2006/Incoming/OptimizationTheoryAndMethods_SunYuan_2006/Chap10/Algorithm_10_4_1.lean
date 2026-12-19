/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import ReasLib.Optimization.Algorithms.AugmentedLagrangian

open scoped BigOperators
open ReasLib.Optimization.Constraints (MixedConstraintProblem)
open AugmentedLagrangianMethod

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Algorithm_10_4_1.lean
The augmented Lagrangian is given by (10.4.5), and the equality and inequality multiplier
updates are (10.4.7) and (10.4.8). The coordinate test (10.4.11) compares successive absolute
violations, and the penalty update is (10.4.13). The stopping test uses the ℓ∞ norm of the
signed violation c⁽-⁾, defined in the chapter through StandardPenaltyProblem.
-/

#check @_root_.AugmentedLagrangianMethod
#check @_root_.AugmentedLagrangianMethod.stageObjective
#check @_root_.AugmentedLagrangianMethod.penaltyParameter_update_eq
#check @_root_.AugmentedLagrangianMethod.multiplier_update_eq
#check @_root_.AugmentedLagrangianMethod.terminatedAt_iff
