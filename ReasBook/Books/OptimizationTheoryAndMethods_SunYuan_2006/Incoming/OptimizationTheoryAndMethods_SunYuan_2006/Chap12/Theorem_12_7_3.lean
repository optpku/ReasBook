/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_3
import Mathlib.Tactic.Recall

open Filter
noncomputable section
section Chapter12Theorem1273
variable {n m : ℕ}
local notation "Multiplier" => LagrangeNewtonMultiplier m

-- S-099-L100
recall _root_.smoothExactPenalty_accumulationPoint_isKKTPoint (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank :
      ∀ x : EuclideanSpace ℝ (Fin n),
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : EuclideanSpace ℝ (Fin n),
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : method.IsAccumulationPointOfGeneratedIterates xStar) :
    ∃ lamStar : Multiplier, problem.IsKKTPoint xStar lamStar

end Chapter12Theorem1273
end
