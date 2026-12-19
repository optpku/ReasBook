/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Remark_12_4_extra_1
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
local notation "Point" => LagrangeNewtonPoint
local notation "Multiplier" => LagrangeNewtonMultiplier

-- S-092-L92
recall _root_.maratosSubproblemFeasible_iff (ε : ℝ) (d : Point 2) :
    satisfiesSqpLinearizedConstraints
      (maratosConstraintJacobian ε)
      (maratosProblem.constraintVector (maratosPath ε))
      d ↔
      inner ℝ (gradient maratosConstraint (maratosPath ε)) d =
        -maratosConstraint (maratosPath ε)

-- S-092-L98
recall _root_.maratosL1ExactPenalty_eq (σ : ℝ) (x : Point 2) :
    maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ x =
      maratosObjective x + σ * |maratosConstraint x|

-- S-092-L123
recall _root_.maratosStep_isMinOn_smoothExactPenaltySubproblem (ε : ℝ) :
    IsMinOn
      (sqpSubproblemObjective
        (gradient maratosObjective (maratosPath ε))
        maratosHessian)
      {d |
        satisfiesSqpLinearizedConstraints
          (maratosConstraintJacobian ε)
          (maratosProblem.constraintVector (maratosPath ε))
          d}
      (maratosStep ε)

-- S-092-L131
recall _root_.maratosExample_trialPointError_isBigO_sqPathError :
    Asymptotics.IsBigO (nhds (0 : ℝ))
      (fun ε : ℝ ↦ ‖maratosTrialPoint ε - maratosSolution‖)
      (fun ε : ℝ ↦ ‖maratosPath ε - maratosSolution‖ ^ (2 : ℕ))

-- S-092-L136
recall _root_.maratosExample_objective_atPath (ε : ℝ) :
    maratosObjective (maratosPath ε) = ε ^ (2 : ℕ)

-- S-092-L141
recall _root_.maratosExample_constraint_atPath (ε : ℝ) :
    maratosConstraint (maratosPath ε) = 0

-- S-092-L146
recall _root_.maratosExample_objective_atTrialPoint (ε : ℝ) :
    maratosObjective (maratosTrialPoint ε) = 2 * ε ^ (2 : ℕ)

-- S-092-L151
recall _root_.maratosExample_constraint_atTrialPoint (ε : ℝ) :
    maratosConstraint (maratosTrialPoint ε) = -(ε ^ (2 : ℕ))

-- S-092-L158
recall _root_.maratosExample_objective_increases (ε : ℝ) (hε : ε ≠ 0) :
    maratosObjective (maratosTrialPoint ε) > maratosObjective (maratosPath ε)

-- S-092-L166
recall _root_.maratosExample_constraintViolation_increases (ε : ℝ) (hε : ε ≠ 0) :
    |maratosConstraint (maratosTrialPoint ε)| >
      |maratosConstraint (maratosPath ε)|

-- S-092-L175
recall _root_.maratosExample_l1Penalty_increases {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosTrialPoint ε) >
      maratosProblem.toStandardPenaltyProblem.l1ExactPenalty σ (maratosPath ε)

end
end
