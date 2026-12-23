/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_6
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped BigOperators
section
variable {n m : ℕ}
local notation "Point" => LagrangeNewtonPoint n
local notation "Multiplier" => LagrangeNewtonMultiplier m
local notation "Method" => _root_.LagrangeNewtonMethod Point Multiplier
section Theorem1216

-- S-096-L77
recall _root_.lagrangeNewtonMethod_iterate_converges_superlinearly
    (problem : EqualityConstrainedProblem n m) (method : _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (xStar : LagrangeNewtonPoint n) (lambdaStar : LagrangeNewtonMultiplier m)
      (hRegular : method.HasRegularSubsequence problem)
      (hMethod :
        method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
      (hObjectiveContDiffOn :
        ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
      (hConstraintContDiffOn :
        ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
      (hIterateTendsto : Tendsto method.sourceIterate atTop (nhds xStar))
      (hFullColumnRank :
        Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
      (hSecondOrderSufficient :
        problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    : HasSuperlinearConvergenceTo method.sourceIterate xStar

-- S-096-L100
recall _root_.lagrangeNewtonMethod_iterate_error_shifted_isLittleO_prod
    (problem : EqualityConstrainedProblem n m) (method : _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (xStar : LagrangeNewtonPoint n) (lambdaStar : LagrangeNewtonMultiplier m)
      (hRegular : method.HasRegularSubsequence problem)
      (hMethod :
        method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
      (hObjectiveContDiffOn :
        ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
      (hConstraintContDiffOn :
        ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
      (hIterateTendsto : Tendsto method.sourceIterate atTop (nhds xStar))
      (hFullColumnRank :
        Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
      (hSecondOrderSufficient :
        problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    (p : ℕ) :
    (fun k ↦ ‖method.sourceIterate (k + (p + 1)) - xStar‖) =o[atTop]
      (fun k ↦ Finset.prod (Finset.range (p + 1))
        (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖))

end Theorem1216
end
end
