/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_8_1
import Mathlib.Tactic.Recall

noncomputable section
open Filter Asymptotics
section
variable {Point : Type*} [NormedAddCommGroup Point]
namespace HasSuperlinearlyConvergentStep

-- S-100-L184
recall _root_.HasSuperlinearlyConvergentStep.evenSubsequence_hasQSuperlinearConvergenceTo {x : ℕ → Point} {xStar : Point}
    (hx : Tendsto x atTop (nhds xStar))
    (h : HasSuperlinearlyConvergentStep x (twoStepDisplacement x) xStar) :
    HasQSuperlinearConvergenceTo (fun k ↦ x (2 * k)) xStar

end HasSuperlinearlyConvergentStep
end
end

noncomputable section
open Filter Asymptotics
section
variable {n m r : ℕ}
local notation "Point" => LagrangeNewtonPoint n
local notation "Multiplier" => LagrangeNewtonMultiplier m
local notation "Reduced" => LagrangeNewtonPoint r
namespace HasSuperlinearlyConvergentStep

-- S-100-L223
recall _root_.HasSuperlinearlyConvergentStep.of_reducedHessianErrorRatio_tendsto_zero (problem : EqualityConstrainedProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Reduced →L[ℝ] Reduced)
    (ZAt : Point → Reduced →L[ℝ] Point)
    (xStar : Point)
    (lambdaStar : Multiplier)
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    (h_stepDef :
      ∀ k : ℕ,
        IsReducedHessianStep
          (gradient problem.objective (x k))
          ((Matrix.toEuclideanLin (problem.constraintGradientMatrix (x k))).toContinuousLinearMap)
          (problem.constraintVector (x k))
          (B k)
          (ZAt (x k))
          (d k))
    (hZAt_isometry : ∀ k : ℕ, Isometry (ZAt (x k)))
    (h_update : ∀ k : ℕ, x (k + 1) = x k + d k)
    (hx : Tendsto x atTop (nhds xStar))
    (hZAt_continuousAt : ContinuousAt ZAt xStar)
    (hZAt_xStar_reducedNullMap :
      IsReducedNullMap
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap)
        (ZAt xStar))
    (hZAt_xStar_isometry : Isometry (ZAt xStar))
    (h_fullColumnRank :
      Function.Injective
        ((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap))
    (hB_invertible : ∀ k : ℕ, (B k).IsInvertible)
    (h_inverse_bounded : ∃ C > 0, ∀ k : ℕ, ‖(B k).inverse‖ ≤ C)
    (h_modelErrorIsLittleO :
      (fun k ↦
        ‖((B k -
            (ZAt xStar).adjoint.comp
              ((problem.toStandardPenaltyProblem.lagrangianHessianAt xStar lambdaStar).comp
                (ZAt xStar))) ((ZAt (x k)).adjoint (d k)))‖) =o[atTop]
        fun k ↦ ‖d k‖) :
    HasSuperlinearlyConvergentStep x (twoStepDisplacement x) xStar

end HasSuperlinearlyConvergentStep
end
end
