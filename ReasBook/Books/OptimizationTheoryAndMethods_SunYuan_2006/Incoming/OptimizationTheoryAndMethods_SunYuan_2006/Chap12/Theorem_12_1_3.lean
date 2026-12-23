/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_3
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_3.KKTBridge

noncomputable section
section
variable {n m : ℕ}
namespace EqualityConstrainedProblem

-- S-094-L48
recall _root_.EqualityConstrainedProblem.isKKTPoint_iff_toConstrainedOptimizationProblem_isKKTPoint (problem : EqualityConstrainedProblem n m)
    (xStar : LagrangeNewtonPoint n)
    (lamStar : LagrangeNewtonMultiplier m) :
    problem.IsKKTPoint xStar lamStar ↔
      let constrainedProblem := problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem
      constrainedProblem.IsKKTPoint xStar.ofLp lamStar.ofLp

-- S-094-L85
recall _root_.EqualityConstrainedProblem.IsKKTPoint.toIsLagrangeMultiplier_of_contDiff {problem : EqualityConstrainedProblem n m}
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    (h : problem.IsKKTPoint xStar lamStar)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    : problem.toStandardPenaltyProblem.IsLagrangeMultiplier xStar lamStar

end EqualityConstrainedProblem
end
end

open Filter
open scoped BigOperators Matrix.Norms.Elementwise
noncomputable section
section
variable {n m : ℕ}

-- S-094-L131
recall _root_.lagrangeNewton_accumulationPoint_isKKTPoint (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    {xStar : LagrangeNewtonPoint n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hGeneratedAlongSubsequence :
      ∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    ∃ lamStar : LagrangeNewtonMultiplier m, problem.IsKKTPoint xStar lamStar

end
end
