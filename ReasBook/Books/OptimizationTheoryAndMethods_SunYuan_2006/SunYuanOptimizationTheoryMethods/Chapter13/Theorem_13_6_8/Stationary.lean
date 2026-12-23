/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8.KKT

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- Helper for Chapter13 Theorem 13.6.8: a vanishing `Filter.liminf` of the shifted source
residual produces a stationary accumulation point of the shifted iterates. -/
theorem NoStep2Run.existsStationaryAccumulationPoint_of_liminf_eq_zero
    (method : @NoStep2Run m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (h1362 : method.satisfiesAssumption1362)
    (hObjectiveGradientContinuousOn :
      ContinuousOn method.gradientAt h1362.omega)
    (hConstraintResidualContinuousOn :
      ContinuousOn method.constraintResidualAt h1362.omega)
    (hConstraintJacobianContinuousOn :
      ContinuousOn method.constraintJacobianAt h1362.omega)
    (hObjectiveGradient :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ h1362.omega → _root_.gradient objective x = method.gradientAt x)
    (hConstraintJacobian_is_fderiv :
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ h1362.omega →
        fderiv ℝ method.constraintResidualAt x =
          (Matrix.toEuclideanLin (method.constraintJacobianAt x).transpose).toContinuousLinearMap)
    (hLiminf :
      Filter.liminf
          (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
          Filter.atTop = 0) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      xStar ∈ method.stationaryPoints objective ∧
        ∃ φ : ℕ → ℕ,
          StrictMono φ ∧
            Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) := by
  have hCob := method.projectedGradientResidual_isCoboundedUnder_of_compactContinuity
    h1362 hConstraintResidualContinuousOn hObjectiveGradientContinuousOn
  obtain ⟨x, hx, hFeas, φ, hφ, hxlim, hr⟩ :=
    method.existsFeasibleOmegaAccumulationPoint_of_liminf_eq_zero objective
      h1362 hConstraintResidualContinuousOn hCob hLiminf
  have hp := method.projectorGradient_eq_zero_of_convergentShiftedResidualSubsequence
    h1362 hx hObjectiveGradientContinuousOn hConstraintJacobianContinuousOn hxlim hr
  exact ⟨x, method.mem_stationaryPoints_of_feasible_projectorGradient_eq_zero
    objective hFeas hp (hObjectiveGradient x hx) (hConstraintJacobian_is_fderiv x hx), φ, hφ, hxlim⟩

/-- Stationary-point consequence of the removed-Step-2 alternative above: if that alternative
yields `liminf (‖c_(k+1)‖ + ‖P̄_(k+1) g_(k+1)‖) = 0` under Assumption 13.6.2, then the iterate
sequence `{x_k}` of a source-faithful Step-2-removed actual Algorithm 13.6.1 run is not bounded
away from the stationary points of the attached problem `(13.4.1)`-`(13.4.2)`, provided the
recorded first-order data agree with the actual derivatives of the objective and constraint
residuals and are continuous on the compact source set `ω` from Assumption 13.6.2. -/
theorem not_bounded_away_from_stationaryPoints_of_satisfiesAssumption1362
    (method : @NoStep2Run m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    (h1362 : method.satisfiesAssumption1362)
    (hObjectiveGradientContinuousOn :
      ContinuousOn method.gradientAt h1362.omega)
    (hConstraintResidualContinuousOn :
      ContinuousOn method.constraintResidualAt h1362.omega)
    (hConstraintJacobianContinuousOn :
      ContinuousOn method.constraintJacobianAt h1362.omega)
    (hObjectiveGradient :
      ∀ x : EuclideanSpace ℝ (Fin n), _root_.gradient objective x = method.gradientAt x)
    (hConstraintJacobian_is_fderiv :
      ∀ x : EuclideanSpace ℝ (Fin n),
        fderiv ℝ method.constraintResidualAt x =
          (Matrix.toEuclideanLin (method.constraintJacobianAt x).transpose).toContinuousLinearMap) :
    Filter.liminf
        (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1))
        Filter.atTop = 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ k : ℕ, 1 ≤ k ∧
        ∃ xStar : EuclideanSpace ℝ (Fin n),
          xStar ∈ method.stationaryPoints objective ∧
            ‖method.iterate k - xStar‖ < ε := by
  intro hLiminf ε hε
  rcases
      method.existsStationaryAccumulationPoint_of_liminf_eq_zero
        objective
        h1362
        hObjectiveGradientContinuousOn
        hConstraintResidualContinuousOn
        hConstraintJacobianContinuousOn
        (fun x _ => hObjectiveGradient x)
        (fun x _ => hConstraintJacobian_is_fderiv x)
        hLiminf with
    ⟨xStar, hxStar, φ, hφ, hφTendsto⟩
  have hEvent :
      ∀ᶠ j : ℕ in atTop, method.iterate (φ j + 1) ∈ Metric.ball xStar ε :=
    hφTendsto.eventually (Metric.ball_mem_nhds xStar hε)
  rcases Filter.eventually_atTop.1 hEvent with ⟨N, hN⟩
  refine ⟨φ N + 1, Nat.succ_le_succ (Nat.zero_le _), xStar, hxStar, ?_⟩
  -- Pick one subsequence index far enough out that the convergent tail lies in the `ε`-ball.
  simpa [Metric.mem_ball, dist_eq_norm] using hN N le_rfl

end PowellYuanTrustRegionMethod

end
