/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_3_3
import Mathlib.Tactic.Recall

noncomputable section
open scoped BigOperators
section Chapter12Theorem1233ActiveProjection
variable {n m : ℕ}
namespace StandardPenaltyProblem

-- S-098-L49
recall _root_.StandardPenaltyProblem.activeConstraintValues_of_mem_activeConstraintSet (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    problem.activeConstraintValues x xStar i = problem.constraint i x

-- S-098-L56
recall _root_.StandardPenaltyProblem.activeConstraintValues_of_not_mem_activeConstraintSet (problem : StandardPenaltyProblem n m)
    (x xStar : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    problem.activeConstraintValues x xStar i = 0

-- S-098-L78
recall _root_.StandardPenaltyProblem.activeConstraintJacobian_adjoint_apply_of_mem_activeConstraintSet (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∈ problem.activeConstraintSet xStar) :
    ((problem.activeConstraintJacobian x xStar).adjoint p) i =
      dotProduct p
        (@gradient ℝ (EuclideanSpace ℝ (Fin n)) _ _ _ _ (problem.constraint i) x)

-- S-098-L85
recall _root_.StandardPenaltyProblem.activeConstraintJacobian_adjoint_apply_of_not_mem_activeConstraintSet (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n)) {i : Fin m}
    (hi : i ∉ problem.activeConstraintSet xStar) :
    ((problem.activeConstraintJacobian x xStar).adjoint p) i = 0

-- S-098-L99
recall _root_.StandardPenaltyProblem.activeConstraintNullspaceProjection_mapsToKer (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n)) :
    (problem.activeConstraintJacobian x xStar).adjoint
        (problem.activeConstraintNullspaceProjection x xStar p) = 0

-- S-098-L107
recall _root_.StandardPenaltyProblem.activeConstraintNullspaceProjection_fixesKer (problem : StandardPenaltyProblem n m)
    (x xStar p : EuclideanSpace ℝ (Fin n))
    (hp : (problem.activeConstraintJacobian x xStar).adjoint p = 0) :
    problem.activeConstraintNullspaceProjection x xStar p = p

end StandardPenaltyProblem
end Chapter12Theorem1233ActiveProjection
end

noncomputable section
open Filter
section Chapter12Theorem1233
variable {n m : ℕ}
namespace HasSuperlinearlyConvergentStep

-- S-098-L162
recall _root_.HasSuperlinearlyConvergentStep.iff_projectedHessianErrorRatio_tendsto_zero (problem : StandardPenaltyProblem n m)
    (x d : ℕ → EuclideanSpace ℝ (Fin n))
    (B : ℕ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          gradient problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedHessianErrorRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0) :
    HasSuperlinearlyConvergentStep x d h1231.xStar ↔
      Tendsto
        (sqpProjectedHessianErrorRatio
          (fun k ↦ problem.activeConstraintNullspaceProjection (x k) h1231.xStar)
          B
          (problem.lagrangianHessianAt h1231.xStar h1231.lamStar)
          d)
        atTop
        (nhds (0 : ℝ))

end HasSuperlinearlyConvergentStep
end Chapter12Theorem1233
end
