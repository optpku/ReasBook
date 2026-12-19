/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Algorithm_10_4_1
import ReasLib.Optimization.Algorithms.AugmentedLagrangian
import Mathlib.Tactic.Recall

open Filter

noncomputable section

variable {n m : ℕ}

namespace AugmentedLagrangianMethod

#check @_root_.AugmentedLagrangianMethod.finitelyTerminates

#check @_root_.AugmentedLagrangianMethod.finitelyTerminates_iff

#check @_root_.AugmentedLagrangianMethod.objectiveValueAt

recall _root_.AugmentedLagrangianMethod.objectiveValueAt_eq (method : AugmentedLagrangianMethod n m) (k : ℕ) :
    method.objectiveValueAt k = method.problem.objective (method.iterate k)

#check @_root_.AugmentedLagrangianMethod.objectiveFrequentlyBelowEveryReal

#check @_root_.AugmentedLagrangianMethod.objectiveFrequentlyBelowEveryReal_iff

#check @_root_.AugmentedLagrangianMethod.isRunOf

recall _root_.AugmentedLagrangianMethod.isRunOf_iff (method : AugmentedLagrangianMethod n m) (problem : StandardPenaltyProblem n m)
    (ε : ℝ) :
    method.isRunOf problem ε ↔ method.problem = problem ∧ method.tolerance = ε

#check @_root_.AugmentedLagrangianMethod.finiteTerminationOrObjectiveLiminfBot

recall _root_.AugmentedLagrangianMethod.finiteTerminationOrObjectiveLiminfBot_iff (method : AugmentedLagrangianMethod n m) (problem : StandardPenaltyProblem n m)
    (ε : ℝ) :
    method.finiteTerminationOrObjectiveLiminfBot problem ε ↔
      method.isRunOf problem ε ∧
        (method.finitelyTerminates ∨ method.objectiveFrequentlyBelowEveryReal)

end AugmentedLagrangianMethod
