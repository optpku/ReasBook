/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Algorithm_10_4_1
import ReasLib.Optimization.Algorithms.AugmentedLagrangian

open Filter

#check (_root_.AugmentedLagrangianMethod.finitelyTerminates :
  ∀ {n m : ℕ}, AugmentedLagrangianMethod n m → Prop)

#check (_root_.AugmentedLagrangianMethod.finitelyTerminates_iff :
  ∀ {n m : ℕ} (method : AugmentedLagrangianMethod n m),
    method.finitelyTerminates ↔ ∃ k : ℕ, 1 ≤ k ∧ method.terminatedAt k)

#check (_root_.AugmentedLagrangianMethod.objectiveValueAt :
  ∀ {n m : ℕ}, AugmentedLagrangianMethod n m → ℕ → ℝ)

#check (_root_.AugmentedLagrangianMethod.objectiveValueAt_eq :
  ∀ {n m : ℕ} (method : AugmentedLagrangianMethod n m) (k : ℕ),
    method.objectiveValueAt k = method.problem.objective (method.iterate k))

#check (_root_.AugmentedLagrangianMethod.objectiveFrequentlyBelowEveryReal :
  ∀ {n m : ℕ}, AugmentedLagrangianMethod n m → Prop)

#check (_root_.AugmentedLagrangianMethod.objectiveFrequentlyBelowEveryReal_iff :
  ∀ {n m : ℕ} (method : AugmentedLagrangianMethod n m),
    method.objectiveFrequentlyBelowEveryReal ↔
      ∀ r : ℝ, ∃ᶠ k : ℕ in atTop, method.objectiveValueAt k < r)

#check (_root_.AugmentedLagrangianMethod.isRunOf :
  ∀ {n m : ℕ}, AugmentedLagrangianMethod n m → StandardPenaltyProblem n m → ℝ → Prop)

#check (_root_.AugmentedLagrangianMethod.isRunOf_iff :
  ∀ {n m : ℕ} (method : AugmentedLagrangianMethod n m)
    (problem : StandardPenaltyProblem n m) (ε : ℝ),
    method.isRunOf problem ε ↔ method.problem = problem ∧ method.tolerance = ε)

#check (_root_.AugmentedLagrangianMethod.finiteTerminationOrObjectiveLiminfBot :
  ∀ {n m : ℕ}, AugmentedLagrangianMethod n m → StandardPenaltyProblem n m → ℝ → Prop)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Theorem_10_4_2/RunSemantics.lean
The run-level alternative used in Theorem 10.4.2 fixes the problem and tolerance of
an Algorithm 10.4.1 run and requires finite termination or objective liminf `-∞`.
-/
#check (_root_.AugmentedLagrangianMethod.finiteTerminationOrObjectiveLiminfBot_iff :
  ∀ {n m : ℕ} (method : AugmentedLagrangianMethod n m)
    (problem : StandardPenaltyProblem n m) (ε : ℝ),
    method.finiteTerminationOrObjectiveLiminfBot problem ε ↔
      method.isRunOf problem ε ∧
        (method.finitelyTerminates ∨ method.objectiveFrequentlyBelowEveryReal))
