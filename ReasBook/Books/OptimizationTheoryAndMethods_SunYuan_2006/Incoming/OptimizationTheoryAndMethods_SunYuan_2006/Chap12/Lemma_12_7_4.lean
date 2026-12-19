/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
variable {n m : ℕ}
-- S-091-L90
-- Use (12.7.12) directly, including indices with zero error.
recall _root_.eventually_fullStep_along_subsequence_of_trialPoint_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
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
    (hxstar : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκ : StrictMono κ)

    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    ∀ᶠ i : ℕ in atTop,
      method.sourceIterate (κ i + 1) =
        method.sourceIterate (κ i) + method.sourceSearchDirection (κ i)

#check @eventually_fullStep_along_subsequence_of_trialPoint_superlinearStep

end
end
