/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.LiminfLimsup
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_2_2
import SunYuanOptimizationTheoryMethods.Chapter02.Theorem_2_5_8
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_2_1
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_2_2.ConstraintGram

noncomputable section

section Chapter11Theorem1122

variable {basicDim nonbasicDim : ℕ}

namespace VariableEliminationMethod

/-- The Step 2 stationarity residual
`∇ f(x_k) - ∇ c(x_k)ᵀ λ_k`, written in split coordinates with the Step 2 multiplier
`λ_k = method.multiplier k` and the recorded transpose Jacobian blocks `A_B(x_k)` and
`A_N(x_k)` from Algorithm 11.2.1. -/
def stationarityResidualAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  let x := method.iterate k
  ( partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2 -
      Matrix.toEuclideanLin
        (method.basicJacobian k)
        (method.multiplier k)
  , partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2 -
      Matrix.toEuclideanLin
        (method.nonbasicJacobian k)
        (method.multiplier k) )

/-- The Algorithm 11.2.1 Step 2 multiplier from `(11.2.13)`, expressed through the reusable
`reducedMultiplier` API on the current elimination graph. -/
def stepTwoMultiplierAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin basicDim) :=
  reducedMultiplier
    (fun xB xN ↦ method.objective (xB, xN))
    (fun xB xN ↦ method.constraint (xB, xN))
    method.φ
    (method.iterate k).2

/-- The Algorithm 11.2.1 Step 2 stationarity residual
`∇ f(x_k) - ∇ c(x_k)ᵀ λ_k`, where `λ_k` is the multiplier from `(11.2.13)`. -/
def stepTwoStationarityResidualAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  let x := method.iterate k
  let lam := method.stepTwoMultiplierAt k
  ( partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2 -
      Matrix.toEuclideanLin
        (method.basicConstraintJacobianTransposeAt x)
        lam
  , partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2 -
      Matrix.toEuclideanLin
        (method.nonbasicConstraintJacobianTransposeAt x)
        lam )

/-- The source multiplier `λ_k = [∇ c(x_k)ᵀ]^+ ∇ f(x_k)`, written in split coordinates through
the full Jacobian block formula `(J_k J_kᵀ)⁻¹ (J_k ∇ f(x_k))`, where
`J_kᵀ = [A_B(x_k); A_N(x_k)]`. -/
def sourceMultiplierAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin basicDim) :=
  let x := method.iterate k
  let gradObjectiveAtX :=
    Matrix.toEuclideanLin
        (method.basicConstraintJacobianTransposeAt x).transpose
        (partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2) +
      Matrix.toEuclideanLin
        (method.nonbasicConstraintJacobianTransposeAt x).transpose
        (partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2)
  Matrix.toEuclideanLin ((method.constraintGramAt x)⁻¹) gradObjectiveAtX

/-- The source stationarity residual
`∇ f(x_k) - ∇ c(x_k)ᵀ λ_k`, where `λ_k = [∇ c(x_k)ᵀ]^+ ∇ f(x_k)` is the pseudoinverse multiplier
from Theorem 11.2.2. -/
def sourceStationarityResidualAt
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) (k : ℕ) :
    EuclideanSpace ℝ (Fin basicDim) × EuclideanSpace ℝ (Fin nonbasicDim) :=
  let x := method.iterate k
  let lam := method.sourceMultiplierAt k
  ( partialGradientB (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2 -
      Matrix.toEuclideanLin
        (method.basicConstraintJacobianTransposeAt x)
        lam
  , partialGradientN (fun xB xN ↦ method.objective (xB, xN)) x.1 x.2 -
      Matrix.toEuclideanLin
        (method.nonbasicConstraintJacobianTransposeAt x)
        lam )

/-- In the current `VariableEliminationMethod` owner, the source limit regime `k → ∞` is modeled
by a run that never terminates: the stopping tolerance is `0`, and every stage `k ≥ 1`
remains active. -/
def InfiniteGeneratedRun
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim) : Prop :=
  method.ε = 0 ∧ ∀ k, 1 ≤ k → method.active k

/-- An infinite generated run has zero stopping tolerance in the current owner. -/
theorem InfiniteGeneratedRun.zeroTolerance
    {method : @_root_.VariableEliminationMethod basicDim nonbasicDim}
    (hRun : method.InfiniteGeneratedRun) :
    method.ε = 0 :=
  hRun.1

/-- An infinite generated run stays active at every source index `k ≥ 1`. -/
theorem InfiniteGeneratedRun.active
    {method : @_root_.VariableEliminationMethod basicDim nonbasicDim}
    (hRun : method.InfiniteGeneratedRun)
    {k : ℕ} (hk : 1 ≤ k) :
    method.active k :=
  hRun.2 k hk

/-- At each active stage, the Algorithm 11.2.1 Step 2 multiplier agrees with the recorded
multiplier field. -/
theorem stepTwoMultiplierAt_eq_multiplier_of_active
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.stepTwoMultiplierAt k = method.multiplier k := by
  rcases method.stepTwoSpec_of_active hk hactive with ⟨hAB, _, hBasic, _⟩
  have hIterate :
      (method.iterate k).1 = method.φ (method.iterate k).2 :=
    method.iterate_fst_eq_phi_of_active hk hactive
  have hDet :
      IsUnit (method.basicJacobian k).det :=
    method.basicJacobian_nonsingular k hk hactive
  rw [VariableEliminationMethod.stepTwoMultiplierAt, reducedMultiplier_eq]
  rw [← hIterate, ← hAB, hBasic]
  have hCompose :
      Matrix.toEuclideanLin
          ((method.basicJacobian k)⁻¹)
          (Matrix.toEuclideanLin (method.basicJacobian k) (method.multiplier k)) =
        Matrix.toEuclideanLin
          (((method.basicJacobian k)⁻¹) * method.basicJacobian k)
          (method.multiplier k) := by
    let eBasis := (EuclideanSpace.basisFun (Fin basicDim) ℝ).toBasis
    simpa [Matrix.toEuclideanLin_eq_toLin_orthonormal, eBasis] using
      (Matrix.toLin_mul_apply
        eBasis
        eBasis
        eBasis
        ((method.basicJacobian k)⁻¹)
        (method.basicJacobian k)
        (method.multiplier k)).symm
  rw [hCompose, Matrix.nonsing_inv_mul _ hDet]
  simp [Matrix.toEuclideanLin_eq_toLin_orthonormal]

/-- At each active stage, the Algorithm 11.2.1 Step 2 stationarity residual agrees with the
recorded Step 2 residual. -/
theorem stepTwoStationarityResidualAt_eq_stationarityResidualAt_of_active
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.stepTwoStationarityResidualAt k = method.stationarityResidualAt k := by
  rcases method.stepTwoSpec_of_active hk hactive with ⟨hAB, hAN, _, _⟩
  rw [VariableEliminationMethod.stepTwoStationarityResidualAt,
    VariableEliminationMethod.stationarityResidualAt,
    method.stepTwoMultiplierAt_eq_multiplier_of_active hk hactive]
  simp [VariableEliminationMethod.basicConstraintJacobianTransposeAt,
    VariableEliminationMethod.nonbasicConstraintJacobianTransposeAt,
    hAB, hAN]

/-- At each active stage, the split stationarity residual has zero `x_B`-block and `g̃_k` as
its `x_N`-block by the Step 2 equations `(11.2.12)` and `(11.2.11)`. -/
theorem stationarityResidualAt_eq_zero_reducedGradient_of_active
    (method : @_root_.VariableEliminationMethod basicDim nonbasicDim)
    {k : ℕ} (hk : 1 ≤ k) (hactive : method.active k) :
    method.stationarityResidualAt k = (0, method.reducedGradient k) := by
  rcases method.stepTwoSpec_of_active hk hactive with ⟨_, _, hBasic, hReduced⟩
  simp [VariableEliminationMethod.stationarityResidualAt, hBasic, hReduced]

end VariableEliminationMethod

end Chapter11Theorem1122
