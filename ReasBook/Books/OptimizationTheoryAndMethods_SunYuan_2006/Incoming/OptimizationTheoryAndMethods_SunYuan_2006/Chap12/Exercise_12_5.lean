/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Exercise_12_5
import Mathlib.Tactic.Recall

noncomputable section
section
local notation "Point" => LagrangeNewtonPoint
local notation "Multiplier" => LagrangeNewtonMultiplier

-- S-084-L80
#check @_root_.exercise125SubproblemFeasible_iff
example (θ : ℝ) (d : Point 2) :
    satisfiesSqpLinearizedConstraints
      (exercise125ConstraintJacobian θ)
      (exercise125Problem.constraintVector (exercise125Point θ))
      d ↔
      inner ℝ (gradient exercise125Constraint (exercise125Point θ)) d =
        -exercise125Constraint (exercise125Point θ) := by
  apply _root_.exercise125SubproblemFeasible_iff <;> assumption

-- S-084-L106
recall _root_.exercise125L1ExactPenalty_eq (σ : ℝ) (x : Point 2) :
    exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ x =
      exercise125Objective x + σ * |exercise125Constraint x|

-- S-084-L128
#check @_root_.exercise125SqpStep_isSolution
example (θ : ℝ) :
    isSqpSubproblemSolution
      (gradient exercise125Objective (exercise125Point θ))
      exercise125Hessian
      (exercise125ConstraintJacobian θ)
      (exercise125Problem.constraintVector (exercise125Point θ))
      (exercise125SqpStep θ) := by
  apply _root_.exercise125SqpStep_isSolution <;> assumption

-- S-084-L137
recall _root_.exercise125_penalty_lt_atTrialPoint {σ θ : ℝ} (hσ : 0 ≤ σ) (hθ : Real.sin θ ≠ 0) :
    exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ (exercise125Point θ) <
      exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ
        (exercise125TrialPoint θ)

-- S-084-L149
#check @_root_.exercise125CorrectionStep_isSolution
example (θ : ℝ) :
    IsSecondOrderCorrectionSubproblemSolution
      (gradient exercise125Objective (exercise125Point θ))
      (exercise125SqpStep θ)
      exercise125Hessian
      (exercise125ConstraintJacobian θ)
      (exercise125Problem.constraintVector (exercise125TrialPoint θ))
      (exercise125CorrectionStep θ) := by
  apply _root_.exercise125CorrectionStep_isSolution <;> assumption

-- S-084-L159
recall _root_.exercise125_penalty_atCorrectedPoint_lt {σ : ℝ} (hσ : 0 ≤ σ) :
    ∃ δ > 0, ∀ {θ : ℝ}, 0 < |θ| → |θ| < δ →
      exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ
          (exercise125CorrectedPoint θ) <
        exercise125Problem.toStandardPenaltyProblem.l1ExactPenalty σ
          (exercise125Point θ)

end
end
