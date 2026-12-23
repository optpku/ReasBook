/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Corollary_12_3_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter12Corollary1234
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
local notation "∇" => @gradient ℝ Point _ _ _ _
namespace HasSuperlinearlyConvergentStep
open Asymptotics

-- S-083-L96
recall _root_.HasSuperlinearlyConvergentStep.iff_projectedStationarityResidualRatio_tendsto_zero (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hd : Tendsto d atTop (nhds 0))
    (hl : ∀ i ∈ problem.activeConstraintSet h1231.xStar,
      Tendsto (fun k => lam k i) atTop (nhds (h1231.lamStar i)))
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          ∇ problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedStationarityResidualRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0)
    (hLam :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) + B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k)) :
    HasSuperlinearlyConvergentStep x d h1231.xStar ↔
      Tendsto
        (sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam)
        atTop
        (nhds (0 : ℝ))

end HasSuperlinearlyConvergentStep
end Chapter12Corollary1234
end
