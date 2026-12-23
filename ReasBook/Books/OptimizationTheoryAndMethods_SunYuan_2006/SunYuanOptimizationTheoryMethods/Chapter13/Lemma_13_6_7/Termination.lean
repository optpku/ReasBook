/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_6_1
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_4.StageQuantities

noncomputable section

open scoped Matrix PowellYuan1364

section

variable {m n : ℕ}

/-- The stagewise projector from `(13.6.58)` is the canonical owner
`powellYuanProjector` from Lemma 13.6.4 applied to `A_k`. -/
abbrev PowellYuanTrustRegionMethod.projectedGradientProjectorAt
    (method : @PowellYuanTrustRegionMethod m n) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  P̄[method.constraintJacobian k]

namespace PowellYuanTrustRegionMethod

/-- Unfolding `method.projectedGradientProjectorAt k` recovers the canonical owner `P̄[A_k]`. -/
theorem projectedGradientProjectorAt_eq
    (method : @PowellYuanTrustRegionMethod m n) (k : ℕ) :
    method.projectedGradientProjectorAt k =
      P̄[method.constraintJacobian k] := rfl

/-- The source residual `(13.6.58)` evaluated at stage `k` is `‖c_k‖ + ‖P̄_k g_k‖`, using the
canonical projector `P̄_k = I - A_k (A_k)⁺`. -/
def projectedGradientResidualAt
    (method : @PowellYuanTrustRegionMethod m n) (k : ℕ) : ℝ :=
  ‖method.constraintResidual k‖ +
    ‖Matrix.toEuclideanLin (method.projectedGradientProjectorAt k) (method.gradient k)‖

/-- Unfolding `method.projectedGradientResidualAt k` gives the source residual
`‖c_k‖ + ‖P̄_k g_k‖`. -/
theorem projectedGradientResidualAt_eq
    (method : @PowellYuanTrustRegionMethod m n) (k : ℕ) :
    method.projectedGradientResidualAt k =
      ‖method.constraintResidual k‖ +
        ‖Matrix.toEuclideanLin (method.projectedGradientProjectorAt k) (method.gradient k)‖ := rfl

/-- Source-faithful actual-algorithm owner for Chapter 13 convergence statements: the actual
Powell-Yuan run keeps the textbook Step-2 stopping semantics and records that the stopping
residual is exactly the textbook quantity `‖c_k‖ + ‖P̄_k g_k‖`. -/
structure TerminationRun extends @_root_.PowellYuanTrustRegionMethod m n where
  direction_zero_terminated :
    ∀ k : ℕ, 1 ≤ k → direction k = 0 → toPowellYuanTrustRegionMethod.terminatedAt k
  stoppingResidual_eq_projectedGradientResidual :
    ∀ k : ℕ, 1 ≤ k →
      powellYuanStoppingResidual
          (constraintResidual k)
          (gradient k)
          (constraintJacobian k)
          (multiplier k) =
        toPowellYuanTrustRegionMethod.projectedGradientResidualAt k

/-- Smart constructor for the shared source-faithful actual-algorithm owner used by the Chapter 13
Powell-Yuan convergence items. -/
def toTerminationRun
    (method : @_root_.PowellYuanTrustRegionMethod m n)
    (hDirectionZeroTerminated :
      ∀ k : ℕ, 1 ≤ k → method.direction k = 0 → method.terminatedAt k)
    (hStoppingResidual :
      ∀ k : ℕ, 1 ≤ k →
        powellYuanStoppingResidual
            (method.constraintResidual k)
            (method.gradient k)
            (method.constraintJacobian k)
            (method.multiplier k) =
          method.projectedGradientResidualAt k) :
    @TerminationRun m n where
  toPowellYuanTrustRegionMethod := method
  direction_zero_terminated := hDirectionZeroTerminated
  stoppingResidual_eq_projectedGradientResidual := hStoppingResidual

/-- In a source-faithful actual Algorithm 13.6.1 run, a zero Powell-Yuan direction triggers the
recorded Step-2 stopping test. -/
theorem TerminationRun.terminatedAt_of_direction_eq_zero
    (method : @TerminationRun m n) {k : ℕ} (hk : 1 ≤ k) (hdir : method.direction k = 0) :
    method.terminatedAt k :=
  method.direction_zero_terminated k hk hdir

/-- In a source-faithful actual Algorithm 13.6.1 run, the recorded Step-2 stopping residual is
the textbook residual `‖c_k‖ + ‖P̄_k g_k‖`. -/
theorem TerminationRun.stoppingResidual_eq_projectedGradientResidual_at
    (method : @TerminationRun m n) {k : ℕ} (hk : 1 ≤ k) :
    powellYuanStoppingResidual
        (method.constraintResidual k)
        (method.gradient k)
        (method.constraintJacobian k)
        (method.multiplier k) =
      method.projectedGradientResidualAt k :=
  method.stoppingResidual_eq_projectedGradientResidual k hk

end PowellYuanTrustRegionMethod

end
