/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_5.Stationary

open Filter

noncomputable section

variable {n m : ℕ} (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank : ∀ x, Function.Injective
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature : ∀ k : ℕ, 1 ≤ k → ∀ d,
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix
        (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxstar : Tendsto method.sourceIterate atTop (nhds xStar))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (htrial : HasSuperlinearlyConvergentStep
      method.sourceIterate method.sourceSearchDirection xStar)

include hx_bounded hd_bounded hB_bounded hA_fullColumnRank hδ hNullspaceCurvature
  hxstar hObjectiveC2 hConstraintC2 htrial

/-- Theorem 12.7.5, eventual step identity. Use the entire sequence in Lemma 12.7.4.
This includes the frozen iterates after termination. A live step cannot
start at the KKT limit, so no extra condition on zero errors is needed. -/
theorem eventually_fullStep_of_trialPointRatio_tendsto_zero :
    ∀ᶠ k in atTop, method.sourceIterate (k + 1) =
      method.sourceIterate k + method.sourceSearchDirection k := by
  have h : AdaptivePowellYuan.Regular problem method.toSmoothExactPenaltyMethod :=
    ⟨method.isFor,hx_bounded,hd_bounded,hB_bounded,hA_fullColumnRank,
      ⟨δ,hδ,hNullspaceCurvature⟩⟩
  exact (AdaptivePowellYuan.full_and_superlinear h
    (AdaptivePowellYuan.fixed_policy method) hObjectiveC2 hConstraintC2 hxstar htrial).1

/-- Theorem 12.7.5. The full trial point is eventually the next iterate and
the ratio (12.7.19) then gives Q-superlinear convergence. -/
theorem eventually_iterateUpdate_and_hasQSuperlinearConvergenceTo_of_trialPointRatio_tendsto_zero :
    (∀ᶠ k in atTop, method.sourceIterate (k + 1) =
      method.sourceIterate k + method.sourceSearchDirection k) ∧
    HasQSuperlinearConvergenceTo method.sourceIterate xStar := by
  have hupdate := eventually_fullStep_of_trialPointRatio_tendsto_zero
    problem method hx_bounded hd_bounded hB_bounded hA_fullColumnRank hδ
    hNullspaceCurvature hxstar hObjectiveC2 hConstraintC2 htrial
  exact ⟨hupdate, htrial.toHasQSuperlinearConvergenceTo hxstar hupdate⟩

end
