/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import ReasLib.Optimization.Applications.ParabolicPenalty

open Filter
open ReasLib.Optimization.ParabolicPenalty

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_1.lean
The Courant quadratic penalty for the linear objective `-2 * x 0 + x 1` and the
single equality `x 1 - (x 0)^2 = 0` is minimized at `(1, 1 - 1 / (2 * σ))` for
every positive `σ`. The exercise specializes the Chapter 10 surfaces
`StandardPenaltyProblem` and `PenaltyFunction.quadratic` to this equality problem.
-/
#check (_root_.ReasLib.Optimization.ParabolicPenalty.quadratic_isMinOn :
  ∀ (σ : ℝ) (hσ : 0 < σ), IsMinOn (PenaltyFunction.quadratic problem σ hσ)
    Set.univ (penaltyMinimizer σ))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.objective :
  EuclideanSpace ℝ (Fin 2) → ℝ)

#check (_root_.ReasLib.Optimization.ParabolicPenalty.constraint :
  EuclideanSpace ℝ (Fin 2) → ℝ)

#check (_root_.ReasLib.Optimization.ParabolicPenalty.problem : StandardPenaltyProblem 2 1)

#check (_root_.ReasLib.Optimization.ParabolicPenalty.optimizer : EuclideanSpace ℝ (Fin 2))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.penaltyMinimizer :
  ℝ → EuclideanSpace ℝ (Fin 2))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.mem_feasibleSet_iff :
  ∀ (x : EuclideanSpace ℝ (Fin 2)),
    x ∈ problem.feasibleSet ↔ x 1 = (x 0) ^ (2 : ℕ))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.quadratic_apply :
  ∀ (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)),
    PenaltyFunction.quadratic problem σ hσ x = objective x + σ * (constraint x) ^ (2 : ℕ))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.quadratic_eq_completedSquare :
  ∀ (σ : ℝ) (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin 2)),
    PenaltyFunction.quadratic problem σ hσ x =
      (x 0 - 1) ^ (2 : ℕ) + σ * (constraint x + 1 / (2 * σ)) ^ (2 : ℕ) - 1 - 1 / (4 * σ))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.objective_eq_completedSquare_of_feasible :
  ∀ {x : EuclideanSpace ℝ (Fin 2)}, x ∈ problem.feasibleSet →
    problem.objective x = (x 0 - 1) ^ (2 : ℕ) - 1)

#check (_root_.ReasLib.Optimization.ParabolicPenalty.isMinOn_optimizer :
  IsMinOn problem.objective problem.feasibleSet optimizer)

#check (_root_.ReasLib.Optimization.ParabolicPenalty.objective_optimizer :
  problem.objective optimizer = -1)

#check (_root_.ReasLib.Optimization.ParabolicPenalty.penaltyMinimizer_eq_optimizer_sub :
  ∀ (σ : ℝ), penaltyMinimizer σ =
    optimizer - (1 / (2 * σ)) • EuclideanSpace.single 1 (1 : ℝ))

#check (_root_.ReasLib.Optimization.ParabolicPenalty.tendsto_penaltyMinimizer :
  Tendsto penaltyMinimizer atTop (nhds optimizer))
