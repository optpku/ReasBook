/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_1_5
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open Matrix
open scoped Matrix.Norms.Elementwise
section
variable {n m : ℕ}
section Lemma1215
variable
  (method :
    _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
  (xStar : LagrangeNewtonPoint n)
  (lambdaStar : LagrangeNewtonMultiplier m)
namespace LagrangeNewtonMethod

-- S-087-L82
recall _root_.LagrangeNewtonMethod.sourceErrorSum_succ_isBigO (problem : EqualityConstrainedProblem n m)
    (hRegular : method.HasRegularSubsequence problem)
    (hMethod :
      method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
    (hConstraintContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n),
        s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
    (hSourceIterateTendsto :
      Tendsto (fun k ↦ (method.sourcePrimalDualIterate k).1) atTop (nhds xStar))
    (hFullColumnRank :
      Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar) :
    (fun k ↦
      ‖(method.sourcePrimalDualIterate (k + 1)).1 - xStar‖ +
        ‖(method.sourcePrimalDualIterate (k + 1)).2 - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖(method.sourcePrimalDualIterate k).1 - xStar‖ *
          (‖(method.sourcePrimalDualIterate k).1 - xStar‖ +
            ‖(method.sourcePrimalDualIterate k).2 - lambdaStar‖))

end LagrangeNewtonMethod
end Lemma1215
end
end
