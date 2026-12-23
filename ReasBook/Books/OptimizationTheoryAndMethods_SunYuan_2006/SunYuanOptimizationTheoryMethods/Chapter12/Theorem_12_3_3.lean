/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_3_3.CoreProof

noncomputable section

open Filter

section Chapter12Theorem1233

variable {n m : ℕ}

namespace HasSuperlinearlyConvergentStep

/-- Chapter12 Theorem 12.3.3: under Assumption 12.3.1, Assumption 12.3.2, eventual
self-adjointness of the SQP Hessian approximations `B_k`, and eventual nonvanishing of the
denominators in the source ratios `(12.3.11)` and `(12.3.12)`, the SQP step sequence `d_k` is
superlinearly convergent in the sense of `(12.3.11)` if and only if the projected
Hessian-model error ratio `(12.3.12)` tends to `0`, with the active-set projection given by
`problem.activeConstraintNullspaceProjection (x k) h1231.xStar` and the limiting Hessian
operator given by `problem.lagrangianHessianAt h1231.xStar h1231.lamStar`. Here
Assumption 12.3.2 is specialized to the source linear term
`g_k = gradient problem.objective (x k) -
  problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar`,
that is, `∇ f(x_k) - A(x_k) λ*`. -/
theorem iff_projectedHessianErrorRatio_tendsto_zero
    (problem : StandardPenaltyProblem n m)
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
        (nhds (0 : ℝ)) := by
  -- Route correction: keep the public theorem as a thin wrapper so validation does not have to
  -- elaborate the full helper chain in the target file itself.
  exact
    iff_projectedHessianErrorRatio_tendsto_zero_core
      problem x d B h1231 hBselfAdjoint hAssumption1232
      hStepRatioDenominator_ne hProjectedHessianErrorRatioDenominator_ne

end HasSuperlinearlyConvergentStep

end Chapter12Theorem1233
