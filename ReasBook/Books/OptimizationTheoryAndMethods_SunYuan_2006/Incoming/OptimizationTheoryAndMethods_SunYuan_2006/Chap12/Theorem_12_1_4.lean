/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix.Norms.Elementwise
section
variable {n m : ℕ}
local notation "Point" => LagrangeNewtonPoint n
local notation "Multiplier" => LagrangeNewtonMultiplier m
local notation "Method" => _root_.LagrangeNewtonMethod Point Multiplier
section Theorem1214

-- S-095-L79
recall _root_.lagrangeNewtonMethod_converges_quadratically (problem : EqualityConstrainedProblem n m)
    (method : Method)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hRegular : method.HasRegularSubsequence problem)
    (hMethod :
      method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveContDiffOn : objectiveContDiffOnNhds problem xStar)
    (hConstraintContDiffOn : constraintVectorContDiffOnNhds problem xStar)
    (hSourceIterateTendsto : Tendsto method.sourceIterate atTop (nhds xStar))
    (hFullColumnRank :
      Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar) :
    Tendsto method.sourceMultiplier atTop (nhds lambdaStar) ∧
      (fun k ↦
          ‖WithLp.toLp 2
              (method.sourceIterate (k + 1) - xStar,
                method.sourceMultiplier (k + 1) - lambdaStar)‖) =O[
            atTop]
        fun k ↦
          ‖WithLp.toLp 2
              (method.sourceIterate k - xStar,
                method.sourceMultiplier k - lambdaStar)‖ ^ (2 : ℕ)

end Theorem1214
end
end
