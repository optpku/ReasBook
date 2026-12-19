/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7.Termination

noncomputable section

open scoped Matrix PowellYuan1364

namespace PowellYuanTrustRegionMethod

variable {m n : ℕ}

/-- The least-squares multiplier (13.6.5) uses the unshifted gradient.
The last direction in (13.6.7) is the tangent vector from (13.6.8). -/
structure ActualAlgorithmRun extends @TerminationRun m n where
  multiplier_eq_leastSquares : ∀ k, 1 ≤ k →
    multiplier k = (constraintJacobian k)⁺.toEuclideanLin (gradient k)
  projectedDirection_eq_tangent : ∀ k, 1 ≤ k →
    projectedDirection k = (powellYuanProjector (constraintJacobian k)).toEuclideanLin
      (direction k)

def toActualAlgorithmRun
    (method : @_root_.PowellYuanTrustRegionMethod m n)
    (hMultiplier : ∀ k, 1 ≤ k →
      method.multiplier k = (method.constraintJacobian k)⁺.toEuclideanLin (method.gradient k))
    (hProjectedDirection : ∀ k, 1 ≤ k →
      method.projectedDirection k =
        (method.projectedGradientProjectorAt k).toEuclideanLin (method.direction k))
    (hDirectionZeroTerminated :
      ∀ k : ℕ, 1 ≤ k → method.direction k = 0 → method.terminatedAt k) :
    @ActualAlgorithmRun m n where
  toTerminationRun := method.toTerminationRun hDirectionZeroTerminated (by
    intro k hk
    rw [powellYuanStoppingResidual, hMultiplier k hk, projectedGradientResidualAt,
      projectedGradientProjectorAt, powellYuanProjector_eq]
    congr 2
    ext i
    simp [Matrix.toEuclideanLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_mulVec])
  multiplier_eq_leastSquares := hMultiplier
  projectedDirection_eq_tangent := hProjectedDirection

end PowellYuanTrustRegionMethod
