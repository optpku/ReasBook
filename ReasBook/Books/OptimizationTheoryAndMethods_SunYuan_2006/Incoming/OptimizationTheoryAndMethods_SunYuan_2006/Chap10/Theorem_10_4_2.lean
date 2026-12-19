/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_4_2
import Mathlib.Tactic.Recall

noncomputable section
variable {n m : ℕ}

-- S-076-L28
recall _root_.augmentedLagrangianMethod_fixedTolerance_finiteTermination_or_liminfBot (problem : StandardPenaltyProblem n m)
    (hFeasible : Set.Nonempty problem.feasibleSet)
    (method : AugmentedLagrangianMethod n m) {ε η : ℝ}
    (hε : 0 < ε) (hRun : method.isRunOf problem ε)
    (hError : ∀ k, 1 ≤ k → ∀ y,
      method.stageObjective k (method.iterate (k + 1)) ≤ method.stageObjective k y + η) :
    method.finiteTerminationOrObjectiveLiminfBot problem ε

end
