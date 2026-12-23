/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint.OrthantLinearQuadratic

open Filter

/- The exercise uses the objective `x 0 - x 1 + (x 1)^2` on the nonnegative orthant,
with a logarithmic barrier on its interior, an explicit starting point, and an explicit
minimizing path converging to the constrained optimizer. -/

#check (_root_.OrthantLinearQuadratic.objective :
    EuclideanSpace ℝ (Fin 2) → ℝ)

#check (_root_.OrthantLinearQuadratic.constraint :
    Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)

#check (_root_.LogBarrier.logReciprocal :
    ℝ → ℝ)

#check (_root_.OrthantLinearQuadratic.initialPoint :
    EuclideanSpace ℝ (Fin 2))

#check (_root_.LogBarrier.largeNearZero :
    ∀ R : ℝ, ∃ δ > 0, ∀ ⦃c : ℝ⦄, 0 < c → c < δ → R < LogBarrier.logReciprocal c)

#check (@_root_.LogBarrier.antitone :
    ∀ ⦃c₁ c₂ : ℝ⦄, 0 < c₁ → c₁ < c₂ →
      LogBarrier.logReciprocal c₂ ≤ LogBarrier.logReciprocal c₁)

#check (_root_.OrthantLinearQuadratic.problem :
    InteriorPointPenaltyProblem (EuclideanSpace ℝ (Fin 2)) (Fin 2))

#check (_root_.OrthantLinearQuadratic.penaltyFunction_apply :
    ∀ (σ : ℝ) (x : EuclideanSpace ℝ (Fin 2)),
    OrthantLinearQuadratic.problem.penaltyFunction σ x =
      OrthantLinearQuadratic.objective x +
        (1 / σ) *
          (LogBarrier.logReciprocal (OrthantLinearQuadratic.constraint 0 x) +
            LogBarrier.logReciprocal (OrthantLinearQuadratic.constraint 1 x)))

#check (_root_.OrthantLinearQuadratic.mem_feasibleSet_iff :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
    x ∈ OrthantLinearQuadratic.problem.feasibleSet ↔ 0 ≤ x 0 ∧ 0 ≤ x 1)

#check (_root_.OrthantLinearQuadratic.mem_strictFeasibleSet_iff :
    ∀ (x : EuclideanSpace ℝ (Fin 2)),
    x ∈ OrthantLinearQuadratic.problem.strictFeasibleSet ↔ 0 < x 0 ∧ 0 < x 1)

#check (_root_.OrthantLinearQuadratic.initialPoint_mem_strictFeasibleSet :
    OrthantLinearQuadratic.initialPoint ∈ OrthantLinearQuadratic.problem.strictFeasibleSet)

#check (_root_.OrthantLinearQuadratic.barrierMinimizer :
    ℝ → EuclideanSpace ℝ (Fin 2))

#check (_root_.OrthantLinearQuadratic.optimizer :
    EuclideanSpace ℝ (Fin 2))

#check (_root_.OrthantLinearQuadratic.barrierMinimizer_mem_strictFeasibleSet :
    ∀ {σ : ℝ}, 0 < σ →
    OrthantLinearQuadratic.barrierMinimizer σ ∈ OrthantLinearQuadratic.problem.strictFeasibleSet)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_3.lean: for each positive barrier parameter, the
explicit path minimizes the log-barrier objective on the strict feasible region. -/
#check (_root_.OrthantLinearQuadratic.isMinOn_barrierMinimizer :
    ∀ σ : ℝ, 0 < σ →
    IsMinOn
      (OrthantLinearQuadratic.problem.penaltyFunction σ)
      OrthantLinearQuadratic.problem.strictFeasibleSet
      (OrthantLinearQuadratic.barrierMinimizer σ))

#check (_root_.OrthantLinearQuadratic.barrierMinimizer_one_eq_initialPoint :
    OrthantLinearQuadratic.barrierMinimizer 1 = OrthantLinearQuadratic.initialPoint)

#check (_root_.OrthantLinearQuadratic.isMinOn_optimizer :
    IsMinOn
      OrthantLinearQuadratic.problem.objective
      OrthantLinearQuadratic.problem.feasibleSet
      OrthantLinearQuadratic.optimizer)

#check (_root_.OrthantLinearQuadratic.barrierMinimizer_tendsto :
    Tendsto OrthantLinearQuadratic.barrierMinimizer atTop (nhds OrthantLinearQuadratic.optimizer))
