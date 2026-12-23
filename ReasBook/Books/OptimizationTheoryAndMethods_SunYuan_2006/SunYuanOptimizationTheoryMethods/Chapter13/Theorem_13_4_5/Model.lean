/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Jacobian
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Geometry
import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Residual

noncomputable section

open Filter Topology SunYuanProjection
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace AdaptivePenaltyNullSpaceMethod

variable {ambientDim constraintDim tangentDim : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin ambientDim)
local notation "Method" => AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim

/-- The exact penalty uses the sum of absolute values. The stopping test still uses
the Euclidean norm. -/
def constraintOneNorm (u : EuclideanSpace ℝ (Fin constraintDim)) : ℝ :=
  ∑ i, |u i|

/-- Merit at the current stage, allowing the penalty parameter to change. -/
def merit (method : Method) (k : ℕ) := method.penaltyFunction k (method.iterate k)

/-- Model of the exact penalty (13.4.17), normalised at the current point. -/
def sourceQuadraticPenaltyModel (method : Method) (k : ℕ) (d : Point) : ℝ :=
  method.merit k + inner ℝ (method.gradientAt (method.iterate k)) d +
    (1 / 2 : ℝ) * inner ℝ d (Matrix.toEuclideanLin (method.hessianApproximation k) d) +
    method.stageSigma k *
      (constraintOneNorm (method.constraintResidualAt (method.iterate k) +
        method.constraintJacobianLinearization (method.iterate k) d) -
       constraintOneNorm (method.constraintResidualAt (method.iterate k)))

/-- Both actual and predicted reductions refer to the same objective and penalty
parameter, as in (13.4.15)–(13.4.17). -/
structure HasSourceQuadraticPenaltyModel (method : Method) (f : Point → ℝ) : Prop where
  penalty : ∀ k : ℕ, 1 ≤ k → ∀ x,
    method.penaltyFunction k x =
      f x + method.stageSigma k * constraintOneNorm (method.constraintResidualAt x)
  model : ∀ k : ℕ, 1 ≤ k →
    method.predictedModel k = method.sourceQuadraticPenaltyModel k

/-- Bounded derivative data from Theorem 13.4.5. The trial segment condition is
needed also on rejected steps. -/
structure SmoothTrials (method : Method) (f : Point → ℝ) (S : Set Point) : Prop where
  objective : ContDiffOn ℝ 2 f S
  gradient : ∀ x ∈ S, _root_.gradient f x = method.gradientAt x
  constraint : ContDiffOn ℝ 2 method.constraintResidualAt S
  jacobian : ∀ x ∈ S,
    fderiv ℝ method.constraintResidualAt x = method.constraintJacobianLinearization x
  domain : IsOpen S
  iterates : ∀ k : ℕ, 1 ≤ k → method.iterate k ∈ S
  segments : ∀ k : ℕ, 1 ≤ k → ¬method.terminatedAt k →
    segment ℝ (method.iterate k) (method.iterate k + method.trialStep k) ⊆ S
  gradientBound : Bornology.IsBounded (method.gradientAt '' S)
  hessianBound : Bornology.IsBounded ((fun x => fderiv ℝ method.gradientAt x) '' S)
  jacobianBound : Bornology.IsBounded (method.constraintJacobianAt '' S)
  derivativeBound : Bornology.IsBounded
    ((fun x => fderiv ℝ method.constraintJacobianLinearization x) '' S)

variable {f : EuclideanSpace ℝ (Fin ambientDim) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin ambientDim))}
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}

/-- Combine the four derivative bounds in a single number. -/
theorem SmoothTrials.regular (h : method.SmoothTrials f S) :
    ∃ K, TrustRegion.RegularModel S f method.gradientAt method.constraintResidualAt
      method.constraintJacobianLinearization K := by
  obtain ⟨G, hg⟩ := h.gradientBound.subset_closedBall 0
  obtain ⟨B, hb⟩ := h.hessianBound.subset_closedBall 0
  obtain ⟨A, ha⟩ := h.jacobianBound.subset_closedBall 0
  obtain ⟨J, hj⟩ := h.derivativeBound.subset_closedBall 0
  let K := max (max G B) (max 0 (max A J))
  have hgrad (x) (hx : x ∈ S) := h.objective.contDiffAt (h.domain.mem_nhds hx)
  have hc (x) (hx : x ∈ S) := h.constraint.contDiffAt (h.domain.mem_nhds hx)
  refine ⟨K, le_max_of_le_right (le_max_left _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← h.gradient x hx]
    exact ((hgrad x hx).differentiableAt (by norm_num)).hasGradientAt
  · intro x hx
    have hD : DifferentiableAt ℝ (_root_.gradient f) x := by
      have hd : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
        (hgrad x hx).fderiv_right (by norm_num)
      exact ((InnerProductSpace.toDual ℝ Point).symm.contDiff.contDiffAt.comp x hd).differentiableAt
        (by norm_num)
    exact hD.congr_of_eventuallyEq (by
      filter_upwards [h.domain.mem_nhds hx] with y hy using (h.gradient y hy).symm)
  · intro x hx
    refine le_trans ?_ (le_max_of_le_left (le_max_left G B))
    simpa [Metric.mem_closedBall] using hg ⟨x, hx, rfl⟩
  · intro x hx
    refine le_trans ?_ (le_max_of_le_left (le_max_right G B))
    simpa [Metric.mem_closedBall] using hb ⟨x, hx, rfl⟩
  · intro x hx
    rw [← h.jacobian x hx]
    exact ((hc x hx).differentiableAt (by norm_num)).hasFDerivAt
  · intro x hx
    have hd : ContDiffAt ℝ 1 (fderiv ℝ method.constraintResidualAt) x :=
      (hc x hx).fderiv_right (by norm_num)
    exact (hd.differentiableAt (by norm_num)).congr_of_eventuallyEq (by
      filter_upwards [h.domain.mem_nhds hx] with y hy using (h.jacobian y hy).symm)
  · intro x hx
    refine le_trans ?_ (le_max_of_le_right (le_max_of_le_right (le_max_left A J)))
    change ‖(method.constraintJacobianAt x).transpose‖ ≤ A
    rw [transpose_norm]
    simpa [Metric.mem_closedBall] using ha ⟨x, hx, rfl⟩
  · intro x hx
    refine le_trans ?_ (le_max_of_le_right (le_max_of_le_right (le_max_right A J)))
    simpa [Metric.mem_closedBall] using hj ⟨x, hx, rfl⟩

end AdaptivePenaltyNullSpaceMethod
