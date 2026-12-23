/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.EqualityConstrained.LagrangeNewton.Progress
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.RCLike.TangentCone
import Mathlib.Topology.MetricSpace.Sequences
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_6_1
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_2
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_3.KKTBridge
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_2.Bridge
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_1_5.CurrentBaseTaylor

noncomputable section

open Filter
open Matrix
open scoped Matrix.Norms.Elementwise

section

variable {n m : ℕ}

-- Domain sampling:
-- * primary domain: local asymptotic convergence rates for equality-constrained
--   Lagrange-Newton primal-dual iterates;
-- * inspected owner declarations in the minimal semantic closure:
--   - `HasQuadraticConvergenceTo`
--   - `LagrangeNewtonMethod.primalDualIterate`
--   - `lagrangeNewtonMethod_primalDualIterate_hasQuadraticConvergenceTo`
--   - `lagrangeNewtonMethod_primalDualError_isBigO_square`
-- * source/core/bridge triage:
--   - source-facing layer: the textbook scalar error quantity
--     `‖x_k - xStar‖ + ‖λ_k - lambdaStar‖` from Lemma 12.1.5;
--   - core/canonical layer: the Chapter 03 convergence owner
--     `HasQuadraticConvergenceTo method.primalDualIterate (xStar, lambdaStar)`;
--   - bridge/view layer: the source `=O[atTop]` product estimate for that scalar
--     error quantity;
-- * best owner abstraction: the generated sequence is already owned by
--   `LagrangeNewtonMethod.primalDualIterate`, so this file keeps only the source-facing
--   scalar bridge theorem and does not introduce a second local error owner;
-- * primitive data vs. derived API:
--   - primitive data are the fixed `problem`, `method`, `(xStar, lambdaStar)`, and the
--     Theorem 12.1.4 hypotheses;
--   - the scalar sum-of-norms estimate in this file is derived API built on the existing
--     primal-dual convergence owner.

section Lemma1215

variable
  (method :
    _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
  (xStar : LagrangeNewtonPoint n)
  (lambdaStar : LagrangeNewtonMultiplier m)

namespace LagrangeNewtonMethod

/-- Some subsequence of live KKT systems has bounded inverses.  The derivative is
taken for the signed residual, so it is the symmetric block system (12.1.12).
There is no restriction on the arbitrary raw tail of a terminated run. -/
def HasRegularSubsequence
    (mth : _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (p : EqualityConstrainedProblem n m) : Prop :=
  (∀ j : ℕ, 1 ≤ j → ¬ mth.terminatedAt j) →
    ∃ (χ : ℕ → ℕ) (C : ℝ), StrictMono χ ∧ 0 ≤ C ∧ ∀ᶠ k in atTop,
      let D := fderiv ℝ
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m =>
          ((lagrangeNewtonRootResidual p z.1 z.2).1, -(lagrangeNewtonRootResidual p z.1 z.2).2))
        (mth.primalDualIterate (χ k + 1))
      D.IsInvertible ∧ ‖D.inverse‖ ≤ C

section Main

variable (problem : EqualityConstrainedProblem n m)
variable
  (hMethod :
    method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
  (hObjectiveContDiffOn :
    ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
  (hConstraintContDiffOn :
    ∃ s : Set (LagrangeNewtonPoint n),
      s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
  (hSourceIterateTendsto :
    Tendsto (fun k ↦ (method.sourcePrimalDualIterate k).1) atTop (nhds xStar))
  (hFullColumnRank :
    Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
  (hSecondOrderSufficient :
    problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)

include problem hMethod hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto
  hFullColumnRank hSecondOrderSufficient

/-- Helper for Chapter12 Lemma 12.1.5: the Jacobian action
`Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam` is exactly the multiplier-
weighted sum of equality-constraint gradients. -/
private lemma constraintGradientMatrix_mul_eq_constraintGradientCombination
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Compare both vector-valued expressions coordinatewise after expanding the matrix action.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter12 Lemma 12.1.5: the neighborhood `C³` hypothesis on the objective
upgrades to pointwise `ContDiffAt ℝ 3` regularity at `xStar`. -/
private lemma objectiveContDiffAt_of_contDiffOnNhds :
    ContDiffAt ℝ 3 problem.objective xStar := by
  -- Shrink the neighborhood witness to a metric ball centered at `xStar`.
  rcases hObjectiveContDiffOn with ⟨s, hsNhd, hsC3⟩
  rcases Metric.mem_nhds_iff.mp hsNhd with ⟨r, hr, hball⟩
  have hBallC3 : ContDiffOn ℝ 3 problem.objective (Metric.ball xStar r) := hsC3.mono hball
  exact hBallC3.contDiffAt (Metric.ball_mem_nhds xStar hr)

/-- Helper for Chapter12 Lemma 12.1.5: each scalar constraint coordinate inherits pointwise
`C³` regularity at `xStar` from the vector-valued neighborhood hypothesis. -/
private lemma constraintContDiffAt_of_constraintVectorContDiffOnNhds (i : Fin m) :
    ContDiffAt ℝ 3 (problem.constraint i) xStar := by
  -- Shrink the neighborhood witness to a metric ball centered at `xStar`.
  rcases hConstraintContDiffOn with ⟨s, hsNhd, hsC3⟩
  rcases Metric.mem_nhds_iff.mp hsNhd with ⟨r, hr, hball⟩
  have hBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar r) := hsC3.mono hball
  have hVectorContDiffAt :
      ContDiffAt ℝ 3 problem.constraintVector xStar :=
    hBallC3.contDiffAt (Metric.ball_mem_nhds xStar hr)
  -- Project the vector-valued regularity to the `i`-th scalar coordinate.
  change ContDiffAt ℝ 3 ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector)
    xStar
  have hApply :
      ContDiffAt ℝ 3 (fun v : LagrangeNewtonMultiplier m ↦ v i) (problem.constraintVector xStar) :=
    (contDiffAt_piLp 2).1 contDiffAt_id i
  simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
    hApply.comp xStar hVectorContDiffAt

/-- Helper for Chapter12 Lemma 12.1.5: a pointwise `C³` fact for `constraintVector` upgrades
each scalar constraint coordinate to the same pointwise regularity. -/
private lemma constraintContDiffAt_of_constraintVectorContDiffAt
    {x : LagrangeNewtonPoint n}
    (hVectorContDiffAt : ContDiffAt ℝ 3 problem.constraintVector x)
    (i : Fin m) :
    ContDiffAt ℝ 3 (problem.constraint i) x := by
  -- Project the vector-valued regularity to the `i`-th scalar coordinate.
  change
    ContDiffAt ℝ 3 ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector)
      x
  have hApply :
      ContDiffAt ℝ 3 (fun v : LagrangeNewtonMultiplier m ↦ v i) (problem.constraintVector x) :=
    (contDiffAt_piLp 2).1 contDiffAt_id i
  simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
    hApply.comp x hVectorContDiffAt

/-- Helper for Chapter12 Lemma 12.1.5: the objective gradient field is continuous at `xStar`
under the neighborhood `C³` hypothesis on `problem.objective`. -/
private lemma objectiveGradient_continuousAt_xStar :
    ContinuousAt (gradient problem.objective) xStar := by
  have hObjectiveContDiffAt :
      ContDiffAt ℝ 3 problem.objective xStar :=
    objectiveContDiffAt_of_contDiffOnNhds
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hGradientContDiffAt : ContDiffAt ℝ 2 (gradient problem.objective) xStar := by
    -- Differentiate the objective once, then transport the derivative through the Riesz map
    -- that defines the Euclidean gradient.
    change
      ContDiffAt ℝ 2
        (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘
          fderiv ℝ problem.objective)
        xStar
    exact
      (LinearIsometryEquiv.contDiff
        ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)).contDiffAt.comp
        xStar
        hObjectiveContDiffAt.fderiv_right_succ
  exact hGradientContDiffAt.continuousAt

/-- Helper for Chapter12 Lemma 12.1.5: the Jacobian matrix field `x ↦ A(x)` is continuous at
`xStar` once each equality constraint coordinate is `C³` near `xStar`. -/
private lemma constraintGradientMatrix_continuousAt_xStar :
    ContinuousAt problem.constraintGradientMatrix xStar := by
  refine continuousAt_pi.2 fun row ↦ ?_
  refine continuousAt_pi.2 fun col ↦ ?_
  have hConstraintContDiffAt :
      ContDiffAt ℝ 3 (problem.constraint col) xStar :=
    constraintContDiffAt_of_constraintVectorContDiffOnNhds
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient col
  have hGradientContinuousAt :
      ContinuousAt (gradient (problem.constraint col)) xStar := by
    have hGradientContDiffAt :
        ContDiffAt ℝ 2 (gradient (problem.constraint col)) xStar := by
      -- Differentiate the scalar constraint once and transport through the Riesz map.
      change
        ContDiffAt ℝ 2
          (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘
            fderiv ℝ (problem.constraint col))
          xStar
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)).contDiffAt.comp
          xStar
          hConstraintContDiffAt.fderiv_right_succ
    exact hGradientContDiffAt.continuousAt
  have hCoordinateContinuousAt :
      ContinuousAt (fun x : LagrangeNewtonPoint n ↦ (gradient (problem.constraint col) x) row) xStar :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).continuousAt.comp hGradientContinuousAt
  -- Each matrix entry is exactly the corresponding gradient coordinate.
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using hCoordinateContinuousAt

/-- Helper for Chapter12 Lemma 12.1.5: the Jacobian matrix field `x ↦ A(x)` is differentiable at
`xStar` under the neighborhood `C³` hypothesis on `problem.constraintVector`. -/
private lemma constraintGradientMatrix_differentiableAt_xStar :
    DifferentiableAt ℝ problem.constraintGradientMatrix xStar := by
  change
    DifferentiableAt ℝ
      (fun x : LagrangeNewtonPoint n ↦
        fun row : Fin n ↦ fun col : Fin m ↦ problem.constraintGradientMatrix x row col)
      xStar
  rw [differentiableAt_pi]
  intro row
  rw [differentiableAt_pi]
  intro col
  have hConstraintContDiffAt :
      ContDiffAt ℝ 3 (problem.constraint col) xStar :=
    constraintContDiffAt_of_constraintVectorContDiffOnNhds
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient col
  have hGradientDiffAt :
      DifferentiableAt ℝ (gradient (problem.constraint col)) xStar := by
    have hGradientContDiffAt :
        ContDiffAt ℝ 2 (gradient (problem.constraint col)) xStar := by
      -- Differentiate the scalar constraint once and transport the derivative through the
      -- Euclidean Riesz equivalence that defines `gradient`.
      change
        ContDiffAt ℝ 2
          (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘
            fderiv ℝ (problem.constraint col))
          xStar
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)).contDiffAt.comp
          xStar
          hConstraintContDiffAt.fderiv_right_succ
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  -- Each matrix entry is the corresponding differentiable gradient coordinate.
  change
    DifferentiableAt ℝ
      ((fun f : LagrangeNewtonPoint n ↦ f row) ∘ gradient (problem.constraint col))
      xStar
  simpa [Function.comp] using
    (PiLp.hasFDerivAt_apply
      (p := 2)
      (𝕜 := ℝ)
      (E := fun _ : Fin n ↦ ℝ)
      (f := gradient (problem.constraint col) xStar)
      row).differentiableAt.comp xStar hGradientDiffAt

omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: applying the Hessian operator at a point agrees with the
Euclidean Hessian matrix action. -/
private lemma genericHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
    {f : LagrangeNewtonPoint n → ℝ}
    {x d : LagrangeNewtonPoint n} :
    hessianAt f x d = Matrix.toEuclideanLin (hessianMatrixAt f x) d := by
  -- Unfold the matrix Hessian once and cancel the bundled Euclidean linear equivalence.
  unfold hessianMatrixAt
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp

omit method xStar lambdaStar hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: if each scalar constraint is `C²` at `x`, then the
Jacobian matrix field `x ↦ A(x)` is continuous at `x`. -/
private lemma constraintGradientMatrix_continuousAt_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    ContinuousAt problem.constraintGradientMatrix x := by
  refine continuousAt_pi.2 fun row ↦ ?_
  refine continuousAt_pi.2 fun col ↦ ?_
  have hGradientContinuousAt :
      ContinuousAt (gradient (problem.constraint col)) x := by
    have hGradientContDiffAt :
        ContDiffAt ℝ 1 (gradient (problem.constraint col)) x := by
      -- Differentiate the scalar constraint once, then transport its derivative through the
      -- Euclidean Riesz equivalence that defines `gradient`.
      change
        ContDiffAt ℝ 1
          (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘
            fderiv ℝ (problem.constraint col))
          x
      exact
        (LinearIsometryEquiv.contDiff
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)).contDiffAt.comp
          x
          (hConstraintC2 col).fderiv_right_succ
    exact hGradientContDiffAt.continuousAt
  have hCoordinateContinuousAt :
      ContinuousAt (fun y : LagrangeNewtonPoint n ↦ (gradient (problem.constraint col) y) row) x :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).continuousAt.comp hGradientContinuousAt
  -- Each matrix entry is the corresponding constraint-gradient coordinate.
  simpa [EqualityConstrainedProblem.constraintGradientMatrix_apply] using hCoordinateContinuousAt

omit method xStar lambdaStar hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: at any current point `(x, lam)`, the centered
multiplier-action term `(z.1, z.2) ↦ A(z.1) (z.2 - lam)` differentiates only in the multiplier
direction at `(x, lam)`, because the centered multiplier factor vanishes at the base point. -/
private lemma centeredConstraintActionUpper_hasFDerivAt_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    HasFDerivAt
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) (z.2 - lam))
      ((let matrixToCLM :
            Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
              LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
            ((Matrix.toEuclideanLin :
                Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
                  (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
              LinearMap.toContinuousLinearMap)
        let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
          matrixToCLM (problem.constraintGradientMatrix x)
        A.comp (ContinuousLinearMap.snd ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))))
      (x, lam) := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
        LinearMap.toContinuousLinearMap)
  let actionField :
      LagrangeNewtonPoint n → LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    fun y ↦ matrixToCLM (problem.constraintGradientMatrix y)
  let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n := actionField x
  -- Route correction: keep the mixed term on its natural owner `A(y) (μ - lam)` and isolate the
  -- vanishing primal-direction contribution as a little-`o` remainder.
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hShiftedDiffTendsto :
      Tendsto
        (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ actionField (x + h.1) - A)
        (nhds 0)
        (nhds 0) := by
    have hShiftCont :
        ContinuousAt
          (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ x + h.1)
          (0, 0) := by
      have hShiftCont' :
          ContinuousAt
            (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ h.1 + x)
            (0, 0) :=
        continuous_fst.continuousAt.add continuousAt_const
      simpa [add_comm] using hShiftCont'
    have hMatrixTendsto :
        Tendsto
          (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            problem.constraintGradientMatrix (x + h.1))
          (nhds 0)
          (nhds (problem.constraintGradientMatrix x)) := by
      have hShiftTendsto :
          Tendsto
            (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ x + h.1)
            (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
            (nhds x) := by
        simpa using hShiftCont.tendsto
      exact
        (constraintGradientMatrix_continuousAt_of_contDiffAt
          (problem := problem)
          (x := x)
          hConstraintC2).tendsto.comp hShiftTendsto
    have hShiftedActionTendsto :
        Tendsto
          (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            matrixToCLM (problem.constraintGradientMatrix (x + h.1)))
          (nhds 0)
          (nhds A) :=
      let hMatrixToCLMContAt : ContinuousAt matrixToCLM (problem.constraintGradientMatrix x) :=
        hMatrixToCLMCont.continuousAt
      hMatrixToCLMContAt.tendsto.comp hMatrixTendsto
    have hConstA :
        Tendsto
          (fun _ : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ A)
          (nhds 0)
          (nhds A) :=
      tendsto_const_nhds
    simpa [actionField, A] using hShiftedActionTendsto.sub hConstA
  have hLittle :
      (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        (actionField (x + h.1) - A) h.2) =o[nhds 0] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hSmall :
        ∀ᶠ h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in
            nhds (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m),
          ‖actionField (x + h.1) - A‖ ≤ c := by
      have hLt :
          ∀ᶠ h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in
              nhds (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m),
            ‖actionField (x + h.1) - A‖ < c := by
        simpa [Metric.mem_ball, dist_eq_norm] using
          hShiftedDiffTendsto.eventually (Metric.ball_mem_nhds 0 hc)
      filter_upwards [hLt] with h hh
      exact le_of_lt hh
    filter_upwards [hSmall] with h hh
    calc
      ‖(actionField (x + h.1) - A) h.2‖ ≤ ‖actionField (x + h.1) - A‖ * ‖h.2‖ := by
            exact (actionField (x + h.1) - A).le_opNorm h.2
      _ ≤ c * ‖h.2‖ := by
            gcongr
      _ ≤ c * ‖h‖ := by
            gcongr
            simpa [Prod.norm_def] using
              (le_max_right ‖h.1‖ ‖h.2‖ : ‖h.2‖ ≤ max ‖h.1‖ ‖h.2‖)
  -- Normalize the `x + h` spelling back to the explicit centered operator variation.
  simpa [actionField, A, matrixToCLM, sub_eq_add_neg] using hLittle

omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: if `f` is `C²` at `x`, then the Hessian action
`(z, d) ↦ hessianMatrixAt f z • d` is continuous at `(x, d)`. -/
private lemma hessianAction_continuousAt_of_contDiffAt
    {f : LagrangeNewtonPoint n → ℝ}
    {x d : LagrangeNewtonPoint n}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ContinuousAt
      (fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦
        Matrix.toEuclideanLin (hessianMatrixAt f p.1) p.2)
      (x, d) := by
  have hHessianContAt :
      ContinuousAt (fun z : LagrangeNewtonPoint n ↦ hessianAt f z) x :=
    continuousAt_hessianAt_of_contDiffAt (f := f) (x := x) hC2
  have hApplyContAt :
      ContinuousAt
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦ hessianAt f p.1 p.2)
        (x, d) := by
    -- Compose the continuous Hessian field with the second-coordinate evaluation.
    exact (hHessianContAt.comp continuousAt_fst).clm_apply continuousAt_snd
  have hRewrite :
      (fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦
        Matrix.toEuclideanLin (hessianMatrixAt f p.1) p.2) =
        (fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦ hessianAt f p.1 p.2) := by
    funext p
    exact
      (genericHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
        (f := f) (x := p.1) (d := p.2)).symm
  -- Return from the Hessian-operator spelling to the Euclidean matrix action.
  rw [hRewrite]
  exact hApplyContAt

omit method xStar lambdaStar hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: if `f` is `C²` at `x`, then the Hessian matrix field
`z ↦ hessianMatrixAt f z` is continuous at `x`. -/
private lemma hessianMatrixAt_continuousAt_of_contDiffAt
    {f : LagrangeNewtonPoint n → ℝ}
    {x : LagrangeNewtonPoint n}
    (hC2 : ContDiffAt ℝ 2 f x) :
    ContinuousAt (fun z : LagrangeNewtonPoint n ↦ hessianMatrixAt f z) x := by
  refine continuousAt_pi.2 fun row ↦ ?_
  refine continuousAt_pi.2 fun col ↦ ?_
  let eCol : LagrangeNewtonPoint n := WithLp.toLp 2 (Pi.single col 1)
  have hActionCont :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n ↦ Matrix.toEuclideanLin (hessianMatrixAt f z) eCol)
        x := by
    -- Freeze the test direction to convert matrix-entry continuity into continuity of the
    -- Hessian action.
    have hPairCont :
        ContinuousAt (fun z : LagrangeNewtonPoint n ↦ (z, eCol)) x :=
      continuousAt_id.prodMk continuousAt_const
    have hActionContBase :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n ↦
            (fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦
              Matrix.toEuclideanLin (hessianMatrixAt f p.1) p.2) (z, eCol))
          x := by
      have hPairTendsto :
          Tendsto (fun z : LagrangeNewtonPoint n ↦ (z, eCol)) (nhds x) (nhds (x, eCol)) :=
        hPairCont
      have hActionEq :
          (fun z : LagrangeNewtonPoint n ↦
            Matrix.toEuclideanLin (hessianMatrixAt f z) eCol) =
            ((fun p : LagrangeNewtonPoint n × LagrangeNewtonPoint n ↦
                Matrix.toEuclideanLin (hessianMatrixAt f p.1) p.2) ∘
              fun z : LagrangeNewtonPoint n ↦ (z, eCol)) := by
        rfl
      rw [hActionEq]
      rw [ContinuousAt]
      simpa [Function.comp] using
        (hessianAction_continuousAt_of_contDiffAt
          (f := f)
          (x := x)
          (d := eCol)
          hC2).tendsto.comp hPairTendsto
    simpa [eCol] using hActionContBase
  have hCoordCont :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n ↦ ((hessianMatrixAt f z) *ᵥ eCol.ofLp) row)
        x := by
    have hCoordContBase :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n ↦
            (Matrix.toEuclideanLin (hessianMatrixAt f z) eCol).ofLp row)
          x :=
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) row).continuousAt.comp hActionCont
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hCoordContBase
  have hEntryEq :
      (fun z : LagrangeNewtonPoint n ↦ ((hessianMatrixAt f z) *ᵥ eCol.ofLp) row) =
        (fun z : LagrangeNewtonPoint n ↦ hessianMatrixAt f z row col) := by
    funext z
    change (((hessianMatrixAt f z) *ᵥ eCol.ofLp) row) = hessianMatrixAt f z row col
    dsimp [eCol]
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  -- Read the chosen coordinate of the Hessian action on the `col` basis vector as the matrix
  -- entry `(row, col)`.
  simpa [hEntryEq] using hCoordCont

omit method xStar lambdaStar hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: if the scalar constraints are `C²` at `x`, then the
Jacobian action `(z, v) ↦ A(z) v` is continuous at `(x, lam)`. -/
private lemma constraintGradientAction_continuousAt_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    ContinuousAt
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) z.2)
      (x, lam) := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
      LinearMap.toContinuousLinearMap
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.toLinearMap.continuous_of_finiteDimensional
  have hMatrixContAt :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          problem.constraintGradientMatrix z.1)
        (x, lam) := by
    -- Restrict the pointwise continuity of `A(x)` to the first coordinate of the pair owner.
    simpa [Function.comp] using
      (ContinuousAt.comp'
        (constraintGradientMatrix_continuousAt_of_contDiffAt
          (problem := problem) hConstraintC2)
        continuous_fst.continuousAt)
  have hCLMCont :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          matrixToCLM (problem.constraintGradientMatrix z.1))
        (x, lam) := by
    -- First move `A(z)` into the continuous-linear-map owner, then restrict to the first
    -- coordinate of the pair.
    exact hMatrixToCLMCont.continuousAt.comp hMatrixContAt
  -- Evaluate the continuous-linear-map field at the live multiplier coordinate.
  simpa [matrixToCLM] using hCLMCont.clm_apply continuousAt_snd

/-- Helper for Chapter12 Lemma 12.1.5: fixing `lambdaStar`, the Jacobian action
`x ↦ A(x) lambdaStar` is continuous at `xStar`. -/
private lemma constraintGradientMatrix_mul_lambdaStar_continuousAt_xStar :
    ContinuousAt
      (fun x : LagrangeNewtonPoint n ↦
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lambdaStar)
      xStar := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
      LinearMap.toContinuousLinearMap
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.toLinearMap.continuous_of_finiteDimensional
  have hCLMCont :
      ContinuousAt
        (fun x : LagrangeNewtonPoint n ↦ matrixToCLM (problem.constraintGradientMatrix x))
        xStar := by
    exact
      hMatrixToCLMCont.continuousAt.comp
        (constraintGradientMatrix_continuousAt_xStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient)
  -- Evaluate the continuous-linear-map field at the fixed multiplier `lambdaStar`.
  simpa [matrixToCLM] using hCLMCont.clm_apply continuousAt_const

/-- Helper for Chapter12 Lemma 12.1.5: a sufficiently small operator-norm perturbation preserves
half of an existing uniform lower bound. -/
private lemma smallOperatorPerturbationPreservesUniformLowerBound
    (S T : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n)
    {γ0 : ℝ}
    (hγ0_pos : 0 < γ0)
    (hT : ∀ y : LagrangeNewtonMultiplier m, γ0 * ‖y‖ ≤ ‖T y‖)
    (hclose : ‖S - T‖ ≤ γ0 / 2) :
    ∀ y : LagrangeNewtonMultiplier m, (γ0 / 2) * ‖y‖ ≤ ‖S y‖ := by
  -- Bound the perturbation by the operator norm, then absorb it into the lower bound for `T`.
  intro y
  have hPert :
      ‖(S - T) y‖ ≤ (γ0 / 2) * ‖y‖ := by
    calc
      ‖(S - T) y‖ ≤ ‖S - T‖ * ‖y‖ := (S - T).le_opNorm y
      _ ≤ (γ0 / 2) * ‖y‖ := by
        gcongr
  have hTriangle :
      ‖T y‖ ≤ ‖S y‖ + ‖(S - T) y‖ := by
    calc
      ‖T y‖ = ‖S y - (S - T) y‖ := by
        simp
      _ ≤ ‖S y‖ + ‖(S - T) y‖ := norm_sub_le _ _
  nlinarith [hT y, hPert, hTriangle, hγ0_pos]

/-- Helper for Chapter12 Lemma 12.1.5: because `A(xStar)` has full column rank and
`x ↦ A(x)` is continuous, the Jacobian action stays uniformly bounded below on a small ball
around `xStar`. -/
private lemma constraintGradientMatrix_hasUniformLowerBound_near_xStar :
    ∃ r > 0, ∃ κ > 0, ∀ {x : LagrangeNewtonPoint n} {lam : LagrangeNewtonMultiplier m},
      x ∈ Metric.ball xStar r →
      κ * ‖lam‖ ≤ ‖Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam‖ := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
      LinearMap.toContinuousLinearMap
  let A : LagrangeNewtonPoint n →
      LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    fun x ↦ matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAcont : ContinuousAt A xStar := by
    -- Package the matrix field as a continuous-linear-map field before taking the local ball.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (constraintGradientMatrix_continuousAt_xStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient)
  have hAinj : Function.Injective (A xStar : LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n) := by
    simpa [A, matrixToCLM] using hFullColumnRank
  rcases (LinearMap.injective_iff_antilipschitz
      (A xStar : LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).mp hAinj with
    ⟨K0, hK0_pos, hAnti⟩
  let γ0 : ℝ := (K0 : ℝ)⁻¹
  have hγ0_pos : 0 < γ0 := by
    dsimp [γ0]
    positivity
  have hAstarLower : ∀ y : LagrangeNewtonMultiplier m, γ0 * ‖y‖ ≤ ‖A xStar y‖ := by
    intro y
    -- Convert anti-Lipschitz injectivity at the root into a quantitative lower bound.
    simpa [γ0, dist_eq_norm, map_zero] using hAnti.mul_le_dist y 0
  have hClose :
      ∀ᶠ x in nhds xStar, ‖A x - A xStar‖ ≤ γ0 / 2 := by
    have hCloseLt :
        ∀ᶠ x in nhds xStar, ‖A x - A xStar‖ < γ0 / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hAcont.tendsto.eventually (Metric.ball_mem_nhds (A xStar) (half_pos hγ0_pos))
    filter_upwards [hCloseLt] with x hx
    exact le_of_lt hx
  rcases Metric.mem_nhds_iff.mp hClose with ⟨r, hr_pos, hr_mem⟩
  refine ⟨r, hr_pos, γ0 / 2, half_pos hγ0_pos, ?_⟩
  intro x lam hxball
  have hLower :=
    smallOperatorPerturbationPreservesUniformLowerBound
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      (A x) (A xStar) hγ0_pos hAstarLower (hr_mem hxball) lam
  change γ0 / 2 * ‖lam‖ ≤ ‖(A x) lam‖
  exact hLower

/-- Helper for Chapter12 Lemma 12.1.5: the same local lower bound applies to the centered
multiplier error `lam - lambdaStar`, which is the form needed in the root-centered estimates. -/
private lemma constraintGradientMatrix_hasUniformLowerBound_near_xStar_centered :
    ∃ r : ℝ, ∃ κ : ℝ,
      0 < r ∧ 0 < κ ∧
        ∀ x : LagrangeNewtonPoint n, ∀ lam : LagrangeNewtonMultiplier m,
          x ∈ Metric.ball xStar r →
            κ * ‖(lam - lambdaStar : LagrangeNewtonMultiplier m)‖ ≤
              ‖Matrix.toEuclideanLin (problem.constraintGradientMatrix x)
                  (lam - lambdaStar : LagrangeNewtonMultiplier m)‖ := by
  -- Reuse the uncentered local lower bound on the shifted multiplier `lam - lambdaStar`.
  rcases
      constraintGradientMatrix_hasUniformLowerBound_near_xStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient with
    ⟨r, hr_pos, κ, hκ_pos, hκ⟩
  refine ⟨r, κ, hr_pos, hκ_pos, ?_⟩
  intro x lam hx
  exact hκ hx

/-- Helper for Chapter12 Lemma 12.1.5: the constraint vector field is continuous at `xStar`
under the neighborhood `C³` hypothesis on `problem.constraintVector`. -/
private lemma constraintVector_continuousAt_xStar :
    ContinuousAt problem.constraintVector xStar := by
  rcases hConstraintContDiffOn with ⟨s, hsNhd, hsC3⟩
  rcases Metric.mem_nhds_iff.mp hsNhd with ⟨r, hr, hball⟩
  have hBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar r) := hsC3.mono hball
  -- A `C³` map is continuous at every point of the neighborhood where it is defined.
  exact (hBallC3.contDiffAt (Metric.ball_mem_nhds xStar hr)).continuousAt

/-- Helper for Chapter12 Lemma 12.1.5: at `xStar`, the equality-constrained Lagrangian gradient
is `∇ f(xStar) - A(xStar) λ` under the local `C³` hypotheses. -/
private lemma gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
    (lam : LagrangeNewtonMultiplier m) :
    gradient (fun y ↦ problem.lagrangian y lam) xStar =
      gradient problem.objective xStar -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam := by
  -- Convert the neighborhood `C³` hypotheses into the pointwise `C²` data required by the
  -- Chapter 8 Euclidean Lagrangian gradient formula.
  have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective xStar :=
    (objectiveContDiffAt_of_contDiffOnNhds
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).of_le (by norm_num)
  have hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar := by
    intro i
    exact
      (constraintContDiffAt_of_constraintVectorContDiffOnNhds
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient i).of_le (by norm_num)
  let penaltyProblem := problem.toStandardPenaltyProblem
  let constrainedProblem := penaltyProblem.toConstrainedOptimizationProblem
  have hToLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → LagrangeNewtonPoint n) xStar.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 2 constrainedProblem.objective xStar.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrainedProblem.constraint i) xStar.ofLp := by
    constructor
    · -- The bridge objective is the source objective precomposed with `WithLp.toLp`.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) xStar.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC2.comp xStar.ofLp hToLp
    · intro i
      -- Each equality constraint transports through the same Euclidean bridge.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) xStar.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC2 i).comp xStar.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ constrainedProblem.objective xStar.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      constrainedProblem.HasConstraintGradientsAt xStar.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      constrainedProblem xStar.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      constrainedProblem.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m, constrainedProblem.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      constrainedProblem.euclideanLagrangian lam.ofLp = fun y : LagrangeNewtonPoint n ↦
        problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean bridge back to the native Chapter 12 Lagrangian formula.
    simpa [constrainedProblem, penaltyProblem,
      ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq,
      EqualityConstrainedProblem.lagrangian_eq,
      StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  have hConstraintActionRaw :
      Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam =
        problem.constraintGradientCombination xStar lam :=
    constraintGradientMatrix_mul_eq_constraintGradientCombination
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient xStar lam
  have hConstraintAction :
      ∑ i : Fin m, lam.ofLp i • gradient (problem.constraint i) xStar =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam := by
    simpa [EqualityConstrainedProblem.constraintGradientCombination_eq] using
      hConstraintActionRaw.symm
  -- Rewrite the Euclidean bridge conclusion into the native Chapter 12 Jacobian owner.
  calc
    gradient (fun y ↦ problem.lagrangian y lam) xStar =
        gradient problem.objective xStar -
          ∑ i : Fin m, lam.ofLp i • gradient (problem.constraint i) xStar := by
            simpa [EqualityConstrainedProblem.toStandardPenaltyProblem,
              EqualityConstrainedProblem.lagrangian_eq] using hGradientEq
    _ = gradient problem.objective xStar -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam := by
            rw [hConstraintAction]

omit method xStar lambdaStar hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: if the objective and each scalar constraint are `C²` at
`x`, then the equality-constrained Lagrangian gradient at `x` is `∇ f(x) - A(x) λ`. -/
private lemma gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  let penaltyProblem := problem.toStandardPenaltyProblem
  let constrainedProblem := penaltyProblem.toConstrainedOptimizationProblem
  have hToLp :
      ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → LagrangeNewtonPoint n) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 2 constrainedProblem.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 2 (constrainedProblem.constraint i) x.ofLp := by
    constructor
    · -- The bridge objective is the source objective precomposed with the linear `toLp` map.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC2.comp x.ofLp hToLp
    · intro i
      -- Each equality constraint transports through the same Euclidean bridge.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC2 i).comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ constrainedProblem.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      constrainedProblem.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      constrainedProblem x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      constrainedProblem.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m, constrainedProblem.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      constrainedProblem.euclideanLagrangian lam.ofLp =
        fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean bridge back to the native Chapter 12 Lagrangian formula.
    simpa [constrainedProblem, penaltyProblem,
      ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq,
      EqualityConstrainedProblem.lagrangian_eq,
      StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  have hConstraintActionRaw :
      Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
        problem.constraintGradientCombination x lam := by
    -- Identify the Jacobian action with the canonical multiplier-weighted gradient sum directly.
    ext row
    simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
      EqualityConstrainedProblem.constraintGradientMatrix_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hConstraintAction :
      ∑ i : Fin m, lam.ofLp i • gradient (problem.constraint i) x =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
    simpa [EqualityConstrainedProblem.constraintGradientCombination_eq] using
      hConstraintActionRaw.symm
  -- Rewrite the Euclidean bridge conclusion into the native Chapter 12 Jacobian owner.
  calc
    gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x =
        gradient problem.objective x -
          ∑ i : Fin m, lam.ofLp i • gradient (problem.constraint i) x := by
            simpa [EqualityConstrainedProblem.toStandardPenaltyProblem,
              EqualityConstrainedProblem.lagrangian_eq] using hGradientEq
    _ = gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
            rw [hConstraintAction]

/-- Helper for Chapter12 Lemma 12.1.5: full-column-rank of `A(xStar)` makes the KKT multiplier at
`xStar` unique. -/
private lemma kktMultiplier_eq_of_fullColumnRank
    {lam1 lam2 : LagrangeNewtonMultiplier m}
    (hKKT1 : problem.IsKKTPoint xStar lam1)
    (hKKT2 : problem.IsKKTPoint xStar lam2) :
    lam1 = lam2 := by
  -- Rewrite both stationarity equations into the common Jacobian-action normal form.
  have hStationarity1 := hKKT1.stationarity
  have hStationarity2 := hKKT2.stationarity
  rw [gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lam1] at hStationarity1
  rw [gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lam2] at hStationarity2
  have hAction1 :
      gradient problem.objective xStar =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam1 :=
    sub_eq_zero.mp hStationarity1
  have hAction2 :
      gradient problem.objective xStar =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam2 :=
    sub_eq_zero.mp hStationarity2
  -- Injectivity of the Jacobian action identifies the two multipliers.
  apply hFullColumnRank
  calc
    Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam1 =
        gradient problem.objective xStar := hAction1.symm
    _ = Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam2 := hAction2

/-- Helper for Chapter12 Lemma 12.1.5: the second-order sufficient condition already packages
`lambdaStar` as the canonical KKT multiplier at `xStar`. -/
private lemma kktPoint_at_lambdaStar :
    problem.IsKKTPoint xStar lambdaStar := by
  -- The Chapter 10 SOSC owner already records `lambdaStar` as a Lagrange multiplier.
  exact
    EqualityConstrainedProblem.isKKTPoint_of_toStandardPenaltyProblem_isLagrangeMultiplier
      hSecondOrderSufficient.isLagrangeMultiplier

/-- Helper for Chapter12 Lemma 12.1.5: at the fixed primal point `xStar`, vanishing of the
Chapter 12 root residual is equivalent to the native equality-constrained KKT conditions. -/
private lemma kktPoint_of_isLagrangeNewtonRoot
    {lam : LagrangeNewtonMultiplier m}
    (hRoot : IsLagrangeNewtonRoot problem xStar lam) :
    problem.IsKKTPoint xStar lam := by
  -- Convert the root residual into feasibility plus stationarity of the Lagrangian.
  rw [EqualityConstrainedProblem.isKKTPoint_iff]
  rw [isLagrangeNewtonRoot_iff, lagrangeNewtonRootResidual_eq] at hRoot
  have hStationarityResidual :
      gradient problem.objective xStar -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam = 0 := by
    simpa using congrArg Prod.fst hRoot
  have hConstraintVector : problem.constraintVector xStar = 0 := by
    simpa using congrArg Prod.snd hRoot
  constructor
  · -- The lower residual block is exactly feasibility of `xStar`.
    exact (problem.mem_feasibleSet_iff xStar).2 fun i ↦ by
      exact congrArg (fun v : LagrangeNewtonMultiplier m ↦ v i) hConstraintVector
  · -- The upper residual block is the Lagrangian stationarity equation.
    rw [gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lam]
    exact hStationarityResidual

/-- Helper for Chapter12 Lemma 12.1.5: full-column-rank of `A(xStar)` forces the source root
multiplier at `xStar` to be unique, namely `lambdaStar`. -/
private lemma rootMultiplier_eq_lambdaStar
    {lam : LagrangeNewtonMultiplier m}
    (hRoot : IsLagrangeNewtonRoot problem xStar lam) :
    lam = lambdaStar := by
  -- Convert both root statements to KKT statements and apply multiplier uniqueness.
  exact
    kktMultiplier_eq_of_fullColumnRank
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      (kktPoint_of_isLagrangeNewtonRoot
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hRoot)
      (kktPoint_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient)

/-- Helper for Chapter12 Lemma 12.1.5: because `method` uses the exact Chapter 12 merit
function and tolerance `0`, a terminated stage is exactly a root of the primal-dual residual. -/
private lemma terminatedAt_iff_isLagrangeNewtonRoot {k : ℕ} :
    method.terminatedAt k ↔
      IsLagrangeNewtonRoot problem (method.iterate k) (method.multiplier k) := by
  -- Reuse the earlier stopping-test equivalence instead of reopening the merit positivity proof.
  exact _root_.terminatedAt_iff_isLagrangeNewtonRoot problem method hMethod

/-- Helper for Chapter12 Lemma 12.1.5: if some stage terminates, then the source-facing
primal-dual sequence is eventually constant at the first terminated pair. -/
private lemma sourcePrimalDualIterate_eventually_eq_firstTerminatedPair
    (hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j) :
    ∃ j0 : ℕ,
      1 ≤ j0 ∧ method.terminatedAt j0 ∧
        (∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j) ∧
        ∀ᶠ k in atTop, method.sourcePrimalDualIterate k = method.primalDualIterate j0 := by
  -- Reuse the earlier terminal-pair stabilization theorem instead of duplicating the `Nat.find`
  -- freeze proof locally.
  exact sourcePrimalDualIterate_eventually_eq_terminalPair method hTerminated

/-- Helper for Chapter12 Lemma 12.1.5: if some stage terminates, then the frozen source tail is
eventually exactly the target root pair `(xStar, lambdaStar)`. -/
private lemma sourceTail_eventually_eq_rootPair_of_terminated
    (hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j) :
    ∀ᶠ k in atTop, method.sourcePrimalDualIterate k = (xStar, lambdaStar) := by
  rcases
      sourcePrimalDualIterate_eventually_eq_firstTerminatedPair
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hTerminated with
    ⟨j0, _, hj0_term, _, hTailFrozen⟩
  have hTailIterate :
      ∀ᶠ k in atTop, (method.sourcePrimalDualIterate k).1 = method.iterate j0 := by
    -- Project the eventual pair constancy to the primal component.
    filter_upwards [hTailFrozen] with k hk
    simpa [hk, LagrangeNewtonMethod.primalDualIterate_eq]
  have hTailIterateSymm :
      ∀ᶠ k in atTop, (fun _ : ℕ ↦ method.iterate j0) k = (method.sourcePrimalDualIterate k).1 :=
    hTailIterate.mono fun _ hk ↦ hk.symm
  have hConstIterateTendsto :
      Tendsto (fun k ↦ (method.sourcePrimalDualIterate k).1) atTop (nhds (method.iterate j0)) := by
    -- Eventual constancy identifies the primal limit with the first terminated primal iterate.
    exact Tendsto.congr' hTailIterateSymm tendsto_const_nhds
  have hxj0 : xStar = method.iterate j0 :=
    tendsto_nhds_unique hSourceIterateTendsto hConstIterateTendsto
  have hRootj0 :
      IsLagrangeNewtonRoot problem xStar (method.multiplier j0) := by
    -- Termination gives a root, and the primal convergence hypothesis pins its primal component
    -- down to `xStar`.
    have hRootAtIterate :
        IsLagrangeNewtonRoot problem (method.iterate j0) (method.multiplier j0) :=
      (show method.terminatedAt j0 ↔
          IsLagrangeNewtonRoot problem (method.iterate j0) (method.multiplier j0) from
        terminatedAt_iff_isLagrangeNewtonRoot
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).1 hj0_term
    simpa [hxj0] using hRootAtIterate
  have hLambdaj0 : method.multiplier j0 = lambdaStar :=
    rootMultiplier_eq_lambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hRootj0
  -- Substitute the identified primal and multiplier coordinates into the frozen source tail.
  filter_upwards [hTailFrozen] with k hk
  simpa [hk, LagrangeNewtonMethod.primalDualIterate_eq, hxj0, hLambdaj0]

/-- Helper for Chapter12 Lemma 12.1.5: at every active stage, the recorded Step-2 direction pair
satisfies the concrete Chapter 12 Newton equation. -/
private lemma activeDirectionsSatisfyDirectionEquation
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    lagrangeNewtonDirectionEquation problem
      (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
      0
      (method.iterate k)
      (method.multiplier k)
      (method.pointDirection k)
      (method.multiplierDirection k) = 0 := by
  -- Read the owner-level Step-2 equation through the fixed Chapter 12 source bridge.
  have hSolve :
      method.directionEquation k
        (method.iterate k)
        (method.multiplier k)
        (method.pointDirection k)
        (method.multiplierDirection k) = 0 :=
    method.directionsSolveEquation_at hk hNotTerminated
  rw [hMethod.directionEquation_eq] at hSolve
  simpa [lagrangeNewtonDirectionEquation] using hSolve

/-- Helper for Chapter12 Lemma 12.1.5: at every active stage, the lower block of the Step-2
equation is exactly the vanishing linearized constraint vector. -/
private lemma activeStage_constraintLinearization_eq_zero
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    WithLp.toLp 2
        (fun i ↦
          problem.constraintLinearization (method.iterate k) (method.pointDirection k) i) = 0 := by
  have hDirection :
      lagrangeNewtonDirectionEquation problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        0
        (method.iterate k)
        (method.multiplier k)
        (method.pointDirection k)
        (method.multiplierDirection k) = 0 :=
    activeDirectionsSatisfyDirectionEquation
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk hNotTerminated
  -- Project the direction equation to its lower block before repackaging it as a KKT solve.
  simpa [lagrangeNewtonDirectionEquation] using congrArg Prod.snd hDirection

/-- Helper for Chapter12 Lemma 12.1.5: at every active stage, shifting the Step-2 dual unknown
from `δλ_k` to `λ_k + δλ_k` rewrites the right-hand side against the zero-multiplier residual. -/
private lemma activeStage_shiftedDirectionEquation_asKktSolve
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        k).mulVec
      (Sum.elim
        (method.pointDirection k)
        (method.multiplier k + method.multiplierDirection k)) =
        Sum.elim
          (-(lagrangeNewtonRootResidual problem (method.iterate k) 0).1)
          (lagrangeNewtonRootResidual problem (method.iterate k) 0).2 := by
  let x := method.iterate k
  let lam := method.multiplier k
  let δx := method.pointDirection k
  let δlam := method.multiplierDirection k
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let A := problem.constraintGradientMatrix x
  have hBase :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim δx δlam) =
          Sum.elim
            (-(lagrangeNewtonRootResidual problem x lam).1)
            (lagrangeNewtonRootResidual problem x lam).2 := by
    have hUpperEq :
        W.mulVec δx.ofLp - A.mulVec δlam.ofLp +
            (gradient problem.objective x - Matrix.toEuclideanLin A lam).ofLp = 0 := by
      -- Read the upper block of the active Step-2 equation before isolating the primal KKT row.
      ext i
      simpa [x, lam, δx, δlam, W, A, lagrangeNewtonDirectionEquation, Matrix.toEuclideanLin_apply]
        using congrArg (fun v : LagrangeNewtonPoint n ↦ v i)
          (congrArg Prod.fst <|
            activeDirectionsSatisfyDirectionEquation
              method xStar lambdaStar problem hMethod hObjectiveContDiffOn
              hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
              hSecondOrderSufficient hk hNotTerminated)
    have hUpper :
        W.mulVec δx.ofLp - A.mulVec δlam.ofLp =
          (-(lagrangeNewtonRootResidual problem x lam).1).ofLp := by
      -- Move the residual term to the right-hand side and normalize it to the root residual.
      ext i
      have hUpper_i := congrArg (fun v : Fin n → ℝ ↦ v i) hUpperEq
      have hUpper_i' :
          (W.mulVec δx.ofLp - A.mulVec δlam.ofLp) i =
            -((gradient problem.objective x - Matrix.toEuclideanLin A lam).ofLp i) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa [add_comm, add_left_comm, add_assoc] using hUpper_i
      calc
        (W.mulVec δx.ofLp - A.mulVec δlam.ofLp) i
            = -((gradient problem.objective x - Matrix.toEuclideanLin A lam).ofLp i) := hUpper_i'
        _ = (-(lagrangeNewtonRootResidual problem x lam).1).ofLp i := by
              simp [A, lagrangeNewtonRootResidual_eq, Matrix.toEuclideanLin_apply]
    have hDual :
        -A.transpose.mulVec δx.ofLp = (lagrangeNewtonRootResidual problem x lam).2.ofLp := by
      ext i
      have hLinearized_i :
          problem.constraintLinearization x δx i = 0 := by
        have hLinearized :=
            activeStage_constraintLinearization_eq_zero
              method xStar lambdaStar problem hMethod hObjectiveContDiffOn
              hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
              hSecondOrderSufficient hk hNotTerminated
        simpa [x, δx] using congrArg (fun v : LagrangeNewtonMultiplier m ↦ v i) hLinearized
      have hTransposeMulVec :
          (A.transpose.mulVec δx.ofLp) i =
            ∑ row, A row i * δx.ofLp row := by
        simp [Matrix.mulVec, dotProduct, A]
      have hLinearized_comm :
          problem.constraint i x + ∑ row, A row i * δx.ofLp row = 0 := by
        simpa [EqualityConstrainedProblem.constraintLinearization_eq,
          EqualityConstrainedProblem.constraintGradientMatrix_apply, dotProduct, x, δx, A, mul_comm]
          using hLinearized_i
      have hSum :
          -(∑ row, A row i * δx.ofLp row) = problem.constraint i x := by
        linarith
      calc
        (-(A.transpose.mulVec δx.ofLp)) i = -((A.transpose.mulVec δx.ofLp) i) := by simp
        _ = -(∑ row, A row i * δx.ofLp row) := by rw [hTransposeMulVec]
        _ = problem.constraint i x := hSum
        _ = (lagrangeNewtonRootResidual problem x lam).2.ofLp i := by
              simp [lagrangeNewtonRootResidual_eq, x]
    -- Package the upper and lower blocks into the full active-stage KKT solve.
    simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
      EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
      (kktMatrix_mulVec_sumElim_iff
        W
        A
        (-(lagrangeNewtonRootResidual problem x lam).1)
        (lagrangeNewtonRootResidual problem x lam).2
        δx
        δlam).2 ⟨hUpper, hDual⟩
  have hBaseSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        W
        A
        (-(lagrangeNewtonRootResidual problem x lam).1)
        (lagrangeNewtonRootResidual problem x lam).2
        δx
        δlam := by
    -- Read the block-matrix equation as separate primal and dual identities before shifting.
    simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
      EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
      (kktMatrix_mulVec_sumElim_iff
        W
        A
        (-(lagrangeNewtonRootResidual problem x lam).1)
        (lagrangeNewtonRootResidual problem x lam).2
        δx
        δlam).1 hBase
  have hShiftedPrimal :
      W.mulVec δx - A.mulVec (lam + δlam) =
        -(lagrangeNewtonRootResidual problem x 0).1 := by
    -- Move the old `A(x_k) λ_k` contribution from the residual to the unknown.
    ext i
    have hBase_i := congrFun hBaseSystem.primal_eq i
    calc
      (W.mulVec δx - A.mulVec (lam + δlam)) i
          = (W.mulVec δx - A.mulVec δlam) i - (A.mulVec lam) i := by
              simp [Matrix.mulVec_add, sub_eq_add_neg, add_assoc, add_comm]
      _ = (-(lagrangeNewtonRootResidual problem x lam).1.ofLp) i - (A.mulVec lam.ofLp) i := by
              rw [hBase_i]
      _ = (-(lagrangeNewtonRootResidual problem x 0).1).ofLp i := by
              simp [A, lagrangeNewtonRootResidual_eq, Matrix.toEuclideanLin_apply, sub_eq_add_neg]
  have hShiftedDual :
      -A.transpose.mulVec δx = (lagrangeNewtonRootResidual problem x 0).2 := by
    -- The lower block is independent of the multiplier centering.
    simpa [lagrangeNewtonRootResidual_eq, x, A] using hBaseSystem.dual_eq
  -- Repackage the shifted primal and dual equations into the zero-centered KKT solve.
  simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
    EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
    (kktMatrix_mulVec_sumElim_iff
      W
      A
      (-(lagrangeNewtonRootResidual problem x 0).1)
      (lagrangeNewtonRootResidual problem x 0).2
      δx
      (lam + δlam)).2 ⟨hShiftedPrimal, hShiftedDual⟩

/-- Helper for Chapter12 Lemma 12.1.5: at every active stage, shifting the dual unknown by the
fixed root multiplier `lambdaStar` rewrites the Step-2 equation as the exact source-style KKT
solve centered at `(xStar, lambdaStar)`. -/
private lemma activeStage_shiftedDirectionEquation_asKktSolveAtLambdaStar
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        k).mulVec
      (Sum.elim
        (method.pointDirection k)
        (method.multiplier k + method.multiplierDirection k - lambdaStar)) =
        Sum.elim
          (-(lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar).1)
          (lagrangeNewtonRootResidual problem (method.iterate k) 0).2 := by
  let x := method.iterate k
  let lam := method.multiplier k
  let δx := method.pointDirection k
  let δlam := method.multiplierDirection k
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let A := problem.constraintGradientMatrix x
  have hBase :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim δx (lam + δlam)) =
          Sum.elim
            (-(lagrangeNewtonRootResidual problem x 0).1)
            (lagrangeNewtonRootResidual problem x 0).2 := by
    -- Reuse the already stabilized zero-centered shifted solve before recentering to `lambdaStar`.
    simpa [x, lam, δx, δlam] using
      activeStage_shiftedDirectionEquation_asKktSolve
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk hNotTerminated
  have hBaseSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        W
        A
        (-(lagrangeNewtonRootResidual problem x 0).1)
        (lagrangeNewtonRootResidual problem x 0).2
        δx
        (lam + δlam) := by
    -- Read the zero-centered shifted solve as separate primal and dual block identities.
    simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
      EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
      (kktMatrix_mulVec_sumElim_iff
        W
        A
        (-(lagrangeNewtonRootResidual problem x 0).1)
        (lagrangeNewtonRootResidual problem x 0).2
        δx
        (lam + δlam)).1 hBase
  have hShiftedPrimal :
      W.mulVec δx - A.mulVec (lam + δlam - lambdaStar) =
        -(lagrangeNewtonRootResidual problem x lambdaStar).1 := by
    -- Move the fixed root multiplier contribution from the unknown to the right-hand side.
    ext i
    have hBase_i :
        (W.mulVec δx - A.mulVec (lam + δlam)) i =
          (-(lagrangeNewtonRootResidual problem x 0).1).ofLp i := by
      simpa using congrFun hBaseSystem.primal_eq i
    have hRecenter :
        (W.mulVec δx - A.mulVec (lam + δlam - lambdaStar)) i =
          (W.mulVec δx - A.mulVec (lam + δlam)) i + (A.mulVec lambdaStar.ofLp) i := by
      simp [sub_eq_add_neg, Matrix.mulVec_add, Matrix.mulVec_neg, add_assoc, add_left_comm,
        add_comm]
    calc
      (W.mulVec δx - A.mulVec (lam + δlam - lambdaStar)) i
          = (W.mulVec δx - A.mulVec (lam + δlam)) i + (A.mulVec lambdaStar.ofLp) i :=
            hRecenter
      _ = (-(lagrangeNewtonRootResidual problem x 0).1).ofLp i + (A.mulVec lambdaStar.ofLp) i := by
              rw [hBase_i]
      _ = (-(lagrangeNewtonRootResidual problem x lambdaStar).1).ofLp i := by
              simp [A, lagrangeNewtonRootResidual_eq, Matrix.toEuclideanLin_apply, sub_eq_add_neg]
              ring_nf
  have hShiftedDual :
      -A.transpose.mulVec δx = (lagrangeNewtonRootResidual problem x 0).2 := by
    -- The lower KKT block is independent of the multiplier centering.
    exact hBaseSystem.dual_eq
  -- Repackage the recentered upper block and the unchanged lower block as one KKT solve.
  simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
    EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
    (kktMatrix_mulVec_sumElim_iff
      W
      A
      (-(lagrangeNewtonRootResidual problem x lambdaStar).1)
      (lagrangeNewtonRootResidual problem x 0).2
      δx
      (lam + δlam - lambdaStar)).2 ⟨hShiftedPrimal, hShiftedDual⟩

/-- Helper for Chapter12 Lemma 12.1.5: the signed residual flips the lower root-residual block
so the active-tail Newton equation later matches the standard saddle-point sign convention. -/
private def signedLagrangeNewtonResidual
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  ((lagrangeNewtonRootResidual problem x lam).1, -(lagrangeNewtonRootResidual problem x lam).2)

/-- Helper for Chapter12 Lemma 12.1.5: the signed residual viewed as a single state-space owner
on primal-dual pairs. -/
private abbrev signedLagrangeNewtonResidualState
    (problem : EqualityConstrainedProblem n m) :
    LagrangeNewtonPoint n × LagrangeNewtonMultiplier m →
      LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
  fun z ↦ signedLagrangeNewtonResidual problem z.1 z.2

/-- Helper for Chapter12 Lemma 12.1.5: the signed residual already vanishes at the target root
pair `(xStar, lambdaStar)`. -/
private lemma signedLagrangeNewtonResidual_at_lambdaStar :
    signedLagrangeNewtonResidual problem xStar lambdaStar = 0 := by
  let hKKT :=
    kktPoint_at_lambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hStationarity0 := hKKT.stationarity
  have hStationarity :
      gradient problem.objective xStar -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lambdaStar = 0 := by
    -- Rewrite the KKT stationarity equation into the concrete Chapter 12 residual form.
    rw [gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lambdaStar] at hStationarity0
    exact hStationarity0
  have hConstraintVector :
      problem.constraintVector xStar = 0 := by
    -- Feasibility of the KKT point gives vanishing of every equality constraint coordinate.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  -- Both residual blocks now vanish at the root pair.
  ext <;> simp [signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq, hStationarity,
    hConstraintVector]

/-- Helper for Chapter12 Lemma 12.1.5: the state-space signed residual owner also vanishes at
`(xStar, lambdaStar)`. -/
private lemma signedLagrangeNewtonResidualState_at_lambdaStar :
    signedLagrangeNewtonResidualState problem (xStar, lambdaStar) = 0 := by
  -- Repackage the root-pair vanishing on the single state-space owner.
  simpa [signedLagrangeNewtonResidualState] using
    signedLagrangeNewtonResidual_at_lambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient

/-- Helper for Chapter12 Lemma 12.1.5: for any shifted multiplier accumulation `lamBar`, the
explicit limiting direction `(0, lambdaStar - lamBar)` already satisfies the limiting
Step-2 equation at `(xStar, lamBar)` because it recovers the root residual at
`(xStar, lambdaStar)`. -/
private lemma explicitShiftedLimitDirectionEquation_eq_zero
    (lamBar : LagrangeNewtonMultiplier m) :
    lagrangeNewtonDirectionEquation problem
      (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
      0
      xStar
      lamBar
      0
      (lambdaStar - lamBar) = 0 := by
  have hRootResidualZero :
      signedLagrangeNewtonResidual problem xStar lambdaStar = 0 :=
    signedLagrangeNewtonResidual_at_lambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  -- Route correction: normalize the explicit limit direction once, so the remaining front-end
  -- blocker is only the local quarter-step quotient transport and not the limiting Step-2
  -- algebra.
  ext i
  · have hRootFirst := congrArg (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1 i)
      hRootResidualZero
    simp [lagrangeNewtonDirectionEquation, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] at hRootFirst ⊢
    linarith
  · have hRootSecond := congrArg (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.2 i)
      hRootResidualZero
    simp [lagrangeNewtonDirectionEquation, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq, EqualityConstrainedProblem.constraintLinearization_eq] at hRootSecond ⊢
    linarith

/-- Helper for Chapter12 Lemma 12.1.5: along the convergent primal tail, the root residual with
the fixed multiplier `lambdaStar` tends to `0`. -/
private lemma lagrangeNewtonRootResidual_at_lambdaStar_tendsto_zero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    Tendsto
      (fun k ↦ lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar)
      atTop
      (nhds 0) := by
  have hUpperContinuous :
      ContinuousAt
        (fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).1)
        xStar := by
    -- The upper residual block is the objective gradient minus the fixed-multiplier Jacobian
    -- action, both continuous at the root.
    simpa [lagrangeNewtonRootResidual_eq] using!
      (objectiveGradient_continuousAt_xStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).sub
        (constraintGradientMatrix_mul_lambdaStar_continuousAt_xStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient)
  have hLowerContinuous :
      ContinuousAt
        (fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).2)
        xStar := by
    -- The lower residual block is just the constraint vector field.
    simpa [lagrangeNewtonRootResidual_eq] using
      constraintVector_continuousAt_xStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hKKT :=
    kktPoint_at_lambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hUpperAtStar :
      (lagrangeNewtonRootResidual problem xStar lambdaStar).1 = 0 := by
    have hStationarity := hKKT.stationarity
    -- Rewrite stationarity into the concrete upper-residual spelling at the root.
    rw [gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lambdaStar] at hStationarity
    simpa [lagrangeNewtonRootResidual_eq] using hStationarity
  have hLowerAtStar :
      (lagrangeNewtonRootResidual problem xStar lambdaStar).2 = 0 := by
    -- Feasibility of the root KKT point kills the equality-constraint residual.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  have hUpper :
      Tendsto
        (fun k ↦ (lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar).1)
        atTop
        (nhds 0) := by
    change
      Tendsto
        (((fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).1) ∘
            method.iterate))
        atTop
        (nhds 0)
    simpa [Function.comp, hUpperAtStar] using hUpperContinuous.tendsto.comp hIterateTendsto
  have hLower :
      Tendsto
        (fun k ↦ (lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar).2)
        atTop
        (nhds 0) := by
    change
      Tendsto
        (((fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).2) ∘
            method.iterate))
        atTop
        (nhds 0)
    simpa [Function.comp, hLowerAtStar] using hLowerContinuous.tendsto.comp hIterateTendsto
  -- Combine the upper and lower residual limits into the product-space residual limit.
  change
    Tendsto
      (fun k ↦ lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar)
      atTop
      (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
  simpa [lagrangeNewtonRootResidual_eq, nhds_prod_eq] using Filter.Tendsto.prodMk hUpper hLower

/-- Helper for Chapter12 Lemma 12.1.5: along the convergent primal tail, the signed residual with
the fixed root multiplier also tends to `0`. -/
private lemma signedLagrangeNewtonResidual_at_lambdaStar_tendsto_zero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    Tendsto
      (fun k ↦ signedLagrangeNewtonResidual problem (method.iterate k) lambdaStar)
      atTop
      (nhds 0) := by
  have hResidual :
      Tendsto
        (fun k ↦ lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar)
        atTop
        (nhds 0) :=
    lagrangeNewtonRootResidual_at_lambdaStar_tendsto_zero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hSignedAtZero :
      Tendsto
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ (z.1, -z.2))
        (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
        (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))) := by
    -- The signed residual is just a continuous sign flip on the lower block.
    have hFst :
        Tendsto
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
          (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
          (nhds (0 : LagrangeNewtonPoint n)) :=
      (continuous_fst.continuousAt :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
          ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))).tendsto
    have hNegSnd :
        Tendsto
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ -z.2)
          (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
          (nhds (0 : LagrangeNewtonMultiplier m)) := by
      simpa using!
        (continuous_snd.neg.continuousAt :
          ContinuousAt
            (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ -z.2)
            ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))).tendsto
    simpa [nhds_prod_eq] using Filter.Tendsto.prodMk hFst hNegSnd
  change
    Tendsto
      (((fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ (z.1, -z.2)) ∘
          fun k ↦ lagrangeNewtonRootResidual problem (method.iterate k) lambdaStar))
      atTop
      (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
  simpa [Function.comp, signedLagrangeNewtonResidual] using hSignedAtZero.comp hResidual

/-- Helper for Chapter12 Lemma 12.1.5: the full-state signed residual owner tends to `0` along
the actual primal tail when the multiplier is frozen at `lambdaStar`. -/
private lemma signedLagrangeNewtonResidualState_at_actualTail_tendsto_zero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    Tendsto
      (fun k ↦ signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar))
      atTop
      (nhds 0) := by
  -- Repackage the fixed-`lambdaStar` residual as the single product-state owner.
  simpa [signedLagrangeNewtonResidualState] using
    signedLagrangeNewtonResidual_at_lambdaStar_tendsto_zero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto

/-- Helper for Chapter12 Lemma 12.1.5: the active-stage `lambdaStar`-centered KKT solve can be
rewritten directly in the signed-residual normal form. -/
private lemma activeStage_shiftedDirectionEquation_asSignedResidualSolveAtLambdaStar
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        k).mulVec
      (Sum.elim
        (method.pointDirection k)
        (method.multiplier k + method.multiplierDirection k - lambdaStar)) =
        Sum.elim
          (-(signedLagrangeNewtonResidual problem (method.iterate k) lambdaStar).1)
          (-(signedLagrangeNewtonResidual problem (method.iterate k) lambdaStar).2) := by
  -- Rewrite the previously stabilized `lambdaStar`-centered KKT solve into signed-residual form.
  simpa [signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq] using
    activeStage_shiftedDirectionEquation_asKktSolveAtLambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk hNotTerminated

/-- Helper for Chapter12 Lemma 12.1.5: fixing `lambdaStar`, the local `C²` data implied by the
`C³` neighborhood hypotheses identify the Fréchet derivative of the Lagrangian gradient with the
canonical Hessian operator at `xStar`. -/
private lemma lagrangianGradient_hasFDerivAt_at_lambdaStar :
    HasFDerivAt
      (gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar))
      (hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar)
      xStar := by
  -- Route correction: package the fixed-multiplier Lagrangian as a local `C²` scalar function,
  -- then differentiate its gradient through the canonical Hessian owner.
  have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective xStar :=
    (objectiveContDiffAt_of_contDiffOnNhds
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).of_le (by norm_num)
  have hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) xStar := by
    intro i
    exact
      (constraintContDiffAt_of_constraintVectorContDiffOnNhds
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient i).of_le (by norm_num)
  let lagrangianAt : LagrangeNewtonPoint n → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  let e' : StrongDual ℝ (LagrangeNewtonPoint n) ≃L[ℝ] LagrangeNewtonPoint n :=
    (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm.toContinuousLinearEquiv
  have hLagrangianC2 : ContDiffAt ℝ 2 lagrangianAt xStar := by
    have hConstraintSumC2 :
        ContDiffAt ℝ 2
          (fun y : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lambdaStar i * problem.constraint i y)
          xStar := by
      -- Each scalar constraint stays `C²` at `xStar`, so the fixed weighted sum is also `C²`.
      refine ContDiffAt.sum ?_
      intro i _
      exact contDiffAt_const.mul (hConstraintC2 i)
    -- Assemble the objective and multiplier-weighted constraint sum into the Lagrangian.
    simpa [lagrangianAt, EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveC2.sub hConstraintSumC2
  have hFDerivC1 : ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) xStar :=
    hLagrangianC2.fderiv_right (by norm_num)
  have hfd :
      HasFDerivAt (fderiv ℝ lagrangianAt) (fderiv ℝ (fderiv ℝ lagrangianAt) xStar) xStar :=
    hFDerivC1.differentiableAt (by norm_num) |>.hasFDerivAt
  have hgrad := by
    -- Differentiate `fderiv` once and transport it through the Riesz equivalence defining
    -- `gradient`.
    simpa [gradient, Function.comp, e'] using ((e'.hasFDerivAt).comp xStar hfd)
  have hHessian :
      hessianAt lagrangianAt xStar = fderiv ℝ (gradient lagrangianAt) xStar := by
    -- Keep the derivative in the canonical `hessianAt` spelling used later.
    rw [hessianAt]
  have hTarget :
      (e'.toContinuousLinearMap ∘SL fderiv ℝ (fderiv ℝ lagrangianAt) xStar) =
        hessianAt lagrangianAt xStar := by
    exact
      (show fderiv ℝ (gradient lagrangianAt) xStar = _ from
        (show HasFDerivAt (gradient lagrangianAt) _ xStar from hgrad).fderiv).symm.trans
        hHessian.symm
  exact hgrad.congr_fderiv hTarget

/-- Helper for Chapter12 Lemma 12.1.5: the equality-constraint vector has the expected
coordinatewise Fréchet derivative at `xStar`. -/
private lemma constraintVector_hasFDerivAt_at_xStar :
    HasFDerivAt
      problem.constraintVector
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) xStar))
      xStar := by
  let coordDeriv : LagrangeNewtonPoint n →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) xStar
  have hCoord :
      HasFDerivAt (fun y : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i y)
        coordDeriv xStar := by
    -- Differentiate the packed coordinate family one scalar constraint at a time.
    rw [hasFDerivAt_pi]
    intro i
    exact
      ((constraintContDiffAt_of_constraintVectorContDiffOnNhds
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient i).differentiableAt
        (by norm_num)).hasFDerivAt
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦ problem.constraint i xStar) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i xStar)
  -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
  change HasFDerivAt
    (((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
        fun y : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i y))
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
      coordDeriv)
    xStar
  simpa [Function.comp, coordDeriv, EqualityConstrainedProblem.constraintVector] using
    hToLp.comp xStar hCoord

/-- Helper for Chapter12 Lemma 12.1.5: along the root-centered primal slice, the normalized
owner `x ↦ (∇_x L(x, lambdaStar), -c(x))` has the expected block Fréchet derivative. -/
private lemma lagrangianGradientAndNegConstraint_hasFDerivAt_rootPointSlice :
    HasFDerivAt
      (fun x : LagrangeNewtonPoint n ↦
        (gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x,
          -problem.constraintVector x))
      ((fderiv ℝ
          (fun x : LagrangeNewtonPoint n ↦
            gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
          xStar).prod
        (-fderiv ℝ problem.constraintVector xStar))
      xStar := by
  have hUpper :
      HasFDerivAt
        (fun x : LagrangeNewtonPoint n ↦
          gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        (fderiv ℝ
          (fun x : LagrangeNewtonPoint n ↦
            gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
          xStar)
        xStar := by
    -- Differentiate the frozen-multiplier Lagrangian gradient on the primal slice.
    exact
      lagrangianGradient_hasFDerivAt_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hLower :
      HasFDerivAt
        problem.constraintVector
        (fderiv ℝ problem.constraintVector xStar)
        xStar := by
    -- Reuse the packaged constraint-vector derivative and normalize its `fderiv` spelling.
    have hLowerBase :=
      constraintVector_hasFDerivAt_at_xStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
    exact hLowerBase.congr_fderiv hLowerBase.fderiv.symm
  -- Assemble the signed upper and lower residual blocks on the primal slice.
  simpa using hUpper.prodMk hLower.neg


/-- Helper for Chapter12 Lemma 12.1.5: along the root-centered multiplier slice
`lam ↦ signedLagrangeNewtonResidualState problem (xStar, lam)`, the signed residual is affine,
so its Fréchet derivative is the fixed block operator `(-A(xStar), 0)`. -/
private lemma signedResidualState_hasFDerivAt_rootMultiplierSlice :
    HasFDerivAt
      (fun lam : LagrangeNewtonMultiplier m ↦ signedLagrangeNewtonResidualState problem (xStar, lam))
      ((let matrixToCLM :
            Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
              LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
            ((Matrix.toEuclideanLin :
                Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
                  (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
              LinearMap.toContinuousLinearMap)
        let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
          matrixToCLM (problem.constraintGradientMatrix xStar)
        (-A).prod (0 : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonMultiplier m)))
      lambdaStar := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
        LinearMap.toContinuousLinearMap)
  let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    matrixToCLM (problem.constraintGradientMatrix xStar)
  have hUpper :
      HasFDerivAt
        (fun lam : LagrangeNewtonMultiplier m ↦
          gradient problem.objective xStar -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lam)
        (-A)
        lambdaStar := by
    -- The upper block is constant-minus-linear in the multiplier variable.
    simpa [A, matrixToCLM] using
      (A.hasFDerivAt).const_sub (gradient problem.objective xStar)
  have hLower :
      HasFDerivAt
        (fun _ : LagrangeNewtonMultiplier m ↦ -(problem.constraintVector xStar))
        (0 : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonMultiplier m)
        lambdaStar := by
    -- The lower block is constant on the multiplier slice.
    simpa using
      (hasFDerivAt_const
        (-(problem.constraintVector xStar) : LagrangeNewtonMultiplier m)
        lambdaStar)
  -- Repackage the affine upper block and the constant lower block.
  simpa [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
    lagrangeNewtonRootResidual_eq, A, matrixToCLM] using
    hUpper.prodMk hLower

/-- Helper for Chapter12 Lemma 12.1.5: the multiplier-direction linearization of the
root-centered mixed term `(x, λ) ↦ A(x) (λ - lambdaStar)` at `(xStar, lambdaStar)`. -/
private def centeredConstraintActionUpperDerivative :
    (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ] LagrangeNewtonPoint n :=
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
        LinearMap.toContinuousLinearMap)
  let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    matrixToCLM (problem.constraintGradientMatrix xStar)
  A.comp (ContinuousLinearMap.snd ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))

/-- Helper for Chapter12 Lemma 12.1.5: the root-centered mixed term
`(x, λ) ↦ A(x) (λ - lambdaStar)` differentiates only in the multiplier direction at
`(xStar, lambdaStar)`, because the centered multiplier factor vanishes at the root. -/
private lemma centeredConstraintActionUpper_hasFDerivAt_root :
    HasFDerivAt
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) (z.2 - lambdaStar))
      (centeredConstraintActionUpperDerivative xStar problem)
      (xStar, lambdaStar) := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
        LinearMap.toContinuousLinearMap)
  let actionField : LagrangeNewtonPoint n → LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    fun x ↦ matrixToCLM (problem.constraintGradientMatrix x)
  let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n := actionField xStar
  -- Route correction: keep the mixed term at the natural owner `A(x) (λ - lambdaStar)` and use
  -- continuity of `x ↦ A(x)` to show the primal-direction contribution is little-o.
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hShiftedDiffTendsto :
      Tendsto
        (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ actionField (xStar + h.1) - A)
        (nhds 0)
        (nhds 0) := by
    have hShiftCont :
        ContinuousAt
          (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ xStar + h.1)
          (0, 0) := by
      have hShiftCont' :
          ContinuousAt
            (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ h.1 + xStar)
            (0, 0) :=
        continuous_fst.continuousAt.add continuousAt_const
      simpa [add_comm] using hShiftCont'
    have hMatrixTendsto :
        Tendsto
          (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            problem.constraintGradientMatrix (xStar + h.1))
          (nhds 0)
          (nhds (problem.constraintGradientMatrix xStar)) := by
      have hShiftTendsto :
          Tendsto
            (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ xStar + h.1)
            (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
            (nhds xStar) := by
        simpa using hShiftCont.tendsto
      exact
        (constraintGradientMatrix_continuousAt_xStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).tendsto.comp
          hShiftTendsto
    have hShiftedActionTendsto :
        Tendsto
          (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            matrixToCLM (problem.constraintGradientMatrix (xStar + h.1)))
          (nhds 0)
          (nhds A) :=
      let hMatrixToCLMContAt : ContinuousAt matrixToCLM (problem.constraintGradientMatrix xStar) :=
        hMatrixToCLMCont.continuousAt
      hMatrixToCLMContAt.tendsto.comp hMatrixTendsto
    have hConstA :
        Tendsto
          (fun _ : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ A)
          (nhds 0)
          (nhds A) :=
      tendsto_const_nhds
    simpa [actionField, A] using hShiftedActionTendsto.sub hConstA
  have hLittle :
      (fun h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        (actionField (xStar + h.1) - A) h.2) =o[nhds 0] fun h ↦ h := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hSmall :
        ∀ᶠ h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in nhds (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m),
          ‖actionField (xStar + h.1) - A‖ ≤ c := by
      have hLt :
          ∀ᶠ h : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in nhds (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m),
            ‖actionField (xStar + h.1) - A‖ < c := by
        simpa [Metric.mem_ball, dist_eq_norm] using
          hShiftedDiffTendsto.eventually (Metric.ball_mem_nhds 0 hc)
      filter_upwards [hLt] with h hh
      exact le_of_lt hh
    filter_upwards [hSmall] with h hh
    calc
      ‖(actionField (xStar + h.1) - A) h.2‖ ≤ ‖actionField (xStar + h.1) - A‖ * ‖h.2‖ := by
            exact (actionField (xStar + h.1) - A).le_opNorm h.2
      _ ≤ c * ‖h.2‖ := by
            gcongr
      _ ≤ c * ‖h‖ := by
            gcongr
            simpa [Prod.norm_def] using
              (le_max_right ‖h.1‖ ‖h.2‖ : ‖h.2‖ ≤ max ‖h.1‖ ‖h.2‖)
  -- Normalize the `x + h` spelling back to the explicit centered operator variation.
  simpa [centeredConstraintActionUpperDerivative, actionField, A, matrixToCLM, sub_eq_add_neg]
    using hLittle

/-- Helper for Chapter12 Lemma 12.1.5: evaluating the Hessian operator of the frozen Lagrangian
at `xStar` agrees with the Euclidean Hessian matrix action used in the KKT matrix. -/
private lemma lagrangianHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
    (p : LagrangeNewtonPoint n) :
    hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar p =
      Matrix.toEuclideanLin
        (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
        p := by
  -- Unfold the matrix Hessian once and cancel the Euclidean linear equivalence.
  unfold hessianMatrixAt
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  simp

/-- Helper for Chapter12 Lemma 12.1.5: on the real Euclidean point space,
`dotProduct u v` is the inner product `⟪v, u⟫`. -/
private lemma dotProduct_eq_inner_right
    (u v : LagrangeNewtonPoint n) :
    dotProduct u v = inner ℝ v u := by
  -- Normalize the coordinate `dotProduct` owner to the canonical inner-product owner once.
  simp [dotProduct, PiLp.inner_apply, mul_comm]

/-- Helper for Chapter12 Lemma 12.1.5: at a feasible root, vanishing linearized equality
constraints force each primal/constraint-gradient pairing to vanish. -/
private lemma constraintGradientPairing_eq_zero_of_constraintLinearization_eq_zero
    (p : LagrangeNewtonPoint n)
    (hLinearized : ∀ i : Fin m, problem.constraintLinearization xStar p i = 0)
    (i : Fin m) :
    dotProduct p (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) = 0 := by
  -- Rewrite the linearized equality at the feasible root into the gradient pairing.
  have hFeasible :
      problem.constraint i xStar = 0 := by
    exact
      (problem.mem_feasibleSet_iff xStar).1
        (kktPoint_at_lambdaStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).feasible i
  simpa [EqualityConstrainedProblem.constraintLinearization_eq, hFeasible] using hLinearized i

/-- Helper for Chapter12 Lemma 12.1.5: the lower root-KKT block
`-A(xStar)ᵀ p = 0` is exactly the vanishing of all equality-constraint linearizations at
`xStar`. -/
private lemma constraintLinearization_eq_zero_of_rootDualEquation
    (p : LagrangeNewtonPoint n)
    (hDual :
      -(problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp = 0) :
    ∀ i : Fin m, problem.constraintLinearization xStar p i = 0 := by
  intro i
  -- Read the dual block coordinatewise and rewrite it as the linearized equality equation.
  have hFeasible :
      problem.constraint i xStar = 0 := by
    exact
      (problem.mem_feasibleSet_iff xStar).1
        (kktPoint_at_lambdaStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).feasible i
  have hDual_i :
      (-(problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) i = 0 := by
    exact congrArg (fun v : Fin m → ℝ ↦ v i) hDual
  have hPairing :
      dotProduct p.ofLp
          (fun row : Fin n ↦
            @gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar row) = 0 := by
    simpa [Matrix.mulVec, dotProduct, EqualityConstrainedProblem.constraintGradientMatrix_apply,
      mul_comm] using hDual_i
  simpa [EqualityConstrainedProblem.constraintLinearization_eq, hFeasible] using hPairing

/-- Helper for Chapter12 Lemma 12.1.5: the lower root-KKT block already gives the orthogonality
relation needed in the frozen-kernel argument. -/
private lemma constraintGradientAction_orthogonal_of_rootDualEquation
    (p : LagrangeNewtonPoint n)
    (v : LagrangeNewtonMultiplier m)
    (hDual :
      -(problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp = 0) :
    inner ℝ p (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v) = 0 := by
  have hLinearized :
      ∀ i : Fin m, problem.constraintLinearization xStar p i = 0 :=
    constraintLinearization_eq_zero_of_rootDualEquation
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p hDual
  -- Rewrite the Jacobian action as the multiplier-weighted gradient sum and spend the zero
  -- pairings coordinatewise.
  rw [constraintGradientMatrix_mul_eq_constraintGradientCombination
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient,
    EqualityConstrainedProblem.constraintGradientCombination_eq, inner_sum]
  refine Finset.sum_eq_zero ?_
  intro i _
  have hPairZero :
      dotProduct p (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) = 0 :=
    constraintGradientPairing_eq_zero_of_constraintLinearization_eq_zero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p hLinearized i
  have hInnerRightZero :
      inner ℝ (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) p = 0 := by
    simpa only [dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm] using hPairZero
  have hInnerZero :
      inner ℝ p (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) = 0 := by
    simpa [real_inner_comm] using hInnerRightZero
  rw [inner_smul_right, hInnerZero, mul_zero]

/-- Helper for Chapter12 Lemma 12.1.5: once the primal root-kernel vector vanishes,
full-column-rank of `A(xStar)` forces the multiplier kernel vector to vanish as well. -/
private lemma multiplier_eq_zero_of_rootPrimalEquation
    (v : LagrangeNewtonMultiplier m)
    (hPrimal :
      Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          (0 : LagrangeNewtonPoint n) -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v = 0) :
    v = 0 := by
  -- Injectivity of `A(xStar)` kills the multiplier once the primal component is already zero.
  apply hFullColumnRank
  simpa using hPrimal

/-- Helper for Chapter12 Lemma 12.1.5: the Chapter 10 SOSC quadratic owner at
`(xStar, lambdaStar)` agrees with the native Chapter 12 root-Hessian matrix action. -/
private lemma lagrangianHessianQuadratic_eq_rootHessianMatrixAction
    (p : LagrangeNewtonPoint n) :
    problem.toStandardPenaltyProblem.lagrangianHessianQuadratic xStar lambdaStar p =
      inner ℝ p
        (Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar) p) := by
  let penaltyProblem := problem.toStandardPenaltyProblem
  let constrainedProblem := penaltyProblem.toConstrainedOptimizationProblem
  -- Route correction: rewrite the Chapter 10 quadratic owner to the canonical Hessian form,
  -- then replace the Hessian operator by the Chapter 12 matrix action.
  rw [StandardPenaltyProblem.lagrangianHessianQuadratic_eq,
    ConstrainedOptimizationProblem.lagrangianHessianQuadratic_eq]
  have hEuclideanLagrangian :
      constrainedProblem.euclideanLagrangian lambdaStar.ofLp =
        fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar := by
    -- Normalize the Chapter 10 bridge to the native Chapter 12 Lagrangian spelling.
    simpa [penaltyProblem, constrainedProblem, EqualityConstrainedProblem.toStandardPenaltyProblem,
        EqualityConstrainedProblem.lagrangian_eq, StandardPenaltyProblem.lagrangian_eq] using
      penaltyProblem.euclideanLagrangian_eq_lagrangian lambdaStar
  have hFDerivEq :
      fderiv ℝ (gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)) xStar =
        hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar :=
    (lagrangianGradient_hasFDerivAt_at_lambdaStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).fderiv
  -- Compare the Euclidean Chapter 8 Hessian operator with the native Chapter 12 Hessian matrix.
  calc
    inner ℝ p
        (constrainedProblem.lagrangianHessianAt
          xStar.ofLp
          lambdaStar.ofLp
          p)
        =
      inner ℝ p ((fderiv ℝ (gradient (fun y : LagrangeNewtonPoint n ↦
        problem.lagrangian y lambdaStar)) xStar) p) := by
          simp [ConstrainedOptimizationProblem.lagrangianHessianAt, hEuclideanLagrangian]
    _ = inner ℝ p ((hessianAt (fun y : LagrangeNewtonPoint n ↦
          problem.lagrangian y lambdaStar) xStar) p) := by
          rw [hFDerivEq]
    _ = inner ℝ p
          (Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar) p) := by
          rw [lagrangianHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
            method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
            hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient]

/-- Helper for Chapter12 Lemma 12.1.5: the homogeneous frozen root-KKT system has only the
trivial kernel. -/
private lemma rootKktKernel_eq_zero
    {p : LagrangeNewtonPoint n}
    {v : LagrangeNewtonMultiplier m}
    (hSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
        (problem.constraintGradientMatrix xStar)
        0
        0
        p
        v) :
    p = 0 ∧ v = 0 := by
  have hToLpDiffAt :
      DifferentiableAt ℝ (WithLp.toLp 2 : (Fin n → ℝ) → LagrangeNewtonPoint n) xStar.ofLp :=
    (PiLp.hasFDerivAt_toLp 2 xStar.ofLp).differentiableAt
  have hFeasible :
      xStar ∈ problem.toStandardPenaltyProblem := by
    exact
      (problem.mem_toStandardPenaltyProblem_iff xStar).2
        (kktPoint_at_lambdaStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).feasible
  have hLinearized :
      ∀ i : Fin m, problem.constraintLinearization xStar p i = 0 :=
    constraintLinearization_eq_zero_of_rootDualEquation
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p hSystem.dual_eq
  have hp_mem :
      p ∈ problem.toStandardPenaltyProblem.linearizedFeasibleDirectionSet xStar := by
    -- The lower KKT block gives the equality-only linearized feasibility conditions for `p`.
    rw [StandardPenaltyProblem.mem_linearizedFeasibleDirectionSet_iff]
    refine ⟨hFeasible, ?_, ?_, ?_⟩
    · intro i _
      change DifferentiableAt ℝ ((problem.constraint i) ∘ WithLp.toLp 2) xStar.ofLp
      exact
        ((hSecondOrderSufficient.constraint_contDiffAt i).differentiableAt
          (show (2 : WithTop ℕ∞) ≠ 0 by norm_num)).comp xStar.ofLp hToLpDiffAt
    · intro i hi
      rw [linearizedConstraintPairing_eq_fderiv_constraint
        problem.toStandardPenaltyProblem xStar p i]
      change fderiv ℝ (problem.constraint i) xStar p = 0
      have hInnerZero :
          inner ℝ (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) p = 0 := by
        have hPairZero :
            dotProduct p (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) = 0 :=
          constraintGradientPairing_eq_zero_of_constraintLinearization_eq_zero
            method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
            hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p hLinearized i
        simpa only [dotProduct, PiLp.inner_apply, Real.inner_apply, mul_comm] using hPairZero
      simpa using hInnerZero
    · intro i hi
      exact (Nat.not_le_of_lt i.2 hi).elim
  have hp_zero : p = 0 := by
    by_contra hp_nonzero
    have hPositive :
        0 < problem.toStandardPenaltyProblem.lagrangianHessianQuadratic xStar lambdaStar p :=
      hSecondOrderSufficient.lagrangianHessianQuadratic_pos p hp_mem hp_nonzero
    have hPrimalEq :
        Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
            p =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v := by
      have hPrimalEq' :
          Matrix.toEuclideanLin
              (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
              p -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v = 0 := by
        ext i
        simpa [Matrix.toEuclideanLin_apply] using
          congrArg (fun w : Fin n → ℝ ↦ w i) hSystem.primal_eq
      exact sub_eq_zero.mp hPrimalEq'
    have hOrth :
        inner ℝ p (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v) = 0 :=
      constraintGradientAction_orthogonal_of_rootDualEquation
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p v hSystem.dual_eq
    have hQuadraticZero :
        problem.toStandardPenaltyProblem.lagrangianHessianQuadratic xStar lambdaStar p = 0 := by
      rw [lagrangianHessianQuadratic_eq_rootHessianMatrixAction
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient]
      calc
        inner ℝ p
            (Matrix.toEuclideanLin
              (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar) p) =
            inner ℝ p (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v) := by
              rw [hPrimalEq]
        _ = 0 := hOrth
    exact (ne_of_gt hPositive) hQuadraticZero
  have hv_zero : v = 0 := by
    -- Once the primal kernel vector vanishes, the upper block reduces to `A(xStar) v = 0`.
    apply multiplier_eq_zero_of_rootPrimalEquation
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient v
    simpa [Matrix.toEuclideanLin_apply, hp_zero] using hSystem.primal_eq
  exact ⟨hp_zero, hv_zero⟩

/-- Helper for Chapter12 Lemma 12.1.5: the frozen root-KKT matrix
`kktMatrix (W(xStar, lambdaStar)) (A(xStar))` is invertible. -/
private lemma rootKktMatrix_isUnit :
    IsUnit
      (kktMatrix
        (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
        (problem.constraintGradientMatrix xStar)) := by
  -- Prove injectivity by splitting a kernel vector into primal and multiplier components.
  apply (Matrix.mulVec_injective_iff_isUnit).mp
  intro y₁ y₂ hEq
  let p : LagrangeNewtonPoint n := WithLp.toLp 2 ((y₁ - y₂) ∘ Sum.inl)
  let v : LagrangeNewtonMultiplier m := WithLp.toLp 2 ((y₁ - y₂) ∘ Sum.inr)
  have hy_decomp : y₁ - y₂ = Sum.elim p v := by
    funext i
    cases i <;> simp [p, v]
  have hSub :
      (kktMatrix
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          (problem.constraintGradientMatrix xStar)).mulVec
        (y₁ - y₂) = 0 := by
    simpa [Matrix.mulVec_sub, hEq]
  have hBlock :
      (kktMatrix
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          (problem.constraintGradientMatrix xStar)).mulVec
        (Sum.elim p v) =
          Sum.elim (0 : LagrangeNewtonPoint n) (0 : LagrangeNewtonMultiplier m) := by
    calc
      (kktMatrix
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          (problem.constraintGradientMatrix xStar)).mulVec
        (Sum.elim p v)
          =
        (kktMatrix
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          (problem.constraintGradientMatrix xStar)).mulVec
          (y₁ - y₂) := by
            simpa [hy_decomp]
      _ = 0 := hSub
      _ = Sum.elim (0 : LagrangeNewtonPoint n) (0 : LagrangeNewtonMultiplier m) := by
            ext i <;> cases i <;> rfl
  have hSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
        (problem.constraintGradientMatrix xStar)
        0
        0
        p
        v :=
    (kktMatrix_mulVec_sumElim_iff
      (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
      (problem.constraintGradientMatrix xStar)
      0
      0
      p
      v).1 hBlock
  rcases
      rootKktKernel_eq_zero
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hSystem with
    ⟨hp_zero, hv_zero⟩
  have hp_fun_zero : p.ofLp = 0 := by
    simpa [hp_zero]
  have hv_fun_zero : v.ofLp = 0 := by
    simpa [hv_zero]
  have hZero : y₁ - y₂ = 0 := by
    calc
      y₁ - y₂ = Sum.elim p v := hy_decomp
      _ = Sum.elim (0 : Fin n → ℝ) (0 : Fin m → ℝ) := by
            simp [hp_fun_zero, hv_fun_zero]
      _ = 0 := by
            ext i <;> cases i <;> rfl
  exact sub_eq_zero.mp hZero

/-- Helper for Chapter12 Lemma 12.1.5: once an active stage accepts the full step
`method.stepSizeAt k = 1`, the actual successor primal-dual pair is exactly the Newton-shifted
pair `(x_k + δx_k, λ_k + δλ_k)`. -/
private lemma primalDualIterateSucc_eq_addDirections_of_stepSizeEqOne
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hFullStep : method.stepSizeAt k = 1) :
    method.primalDualIterate (k + 1) =
      ( method.iterate k + method.pointDirection k
      , method.multiplier k + method.multiplierDirection k ) := by
  -- First rewrite the successor as the accepted trial pair, then specialize to `α = 1`.
  rw [LagrangeNewtonMethod.primalDualIterate_eq,
    method.iterate_succ_eq_trialPoint hk hNotTerminated,
    method.multiplier_succ_eq_trialMultiplier hk hNotTerminated]
  simp [lagrangeNewtonTrialPoint_eq, lagrangeNewtonTrialMultiplier_eq, hFullStep]

/-- Helper for Chapter12 Lemma 12.1.5: the pure quadratic term `‖x_k - xStar‖²` is absorbed by
the textbook right-hand side `‖x_k - xStar‖ (‖x_k - xStar‖ + ‖λ_k - lambdaStar‖)`. -/
private lemma iterateErrorSq_le_iterateError_mulErrorSum (k : ℕ) :
    ‖method.iterate k - xStar‖ ^ (2 : ℕ) ≤
      ‖method.iterate k - xStar‖ *
        (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) := by
  -- Spend only positivity of the two norm terms.
  have hIterateNonneg : 0 ≤ ‖method.iterate k - xStar‖ := norm_nonneg _
  have hMultiplierNonneg : 0 ≤ ‖method.multiplier k - lambdaStar‖ := norm_nonneg _
  nlinarith

/-- Helper for Chapter12 Lemma 12.1.5: the scalar sum of the primal and multiplier errors is
controlled by the `L²` norm of the stacked error pair. -/
private lemma pairErrorSum_le_twoPairNorm
    (p : LagrangeNewtonPoint n)
    (q : LagrangeNewtonMultiplier m) :
    ‖p‖ + ‖q‖ ≤ 2 * ‖WithLp.toLp 2 (p, q)‖ := by
  -- Each component norm is bounded by the ambient product `L²` norm, so the scalar sum costs
  -- at most a factor `2`.
  have hp :
      ‖p‖ ≤ ‖WithLp.toLp 2 (p, q)‖ := by
    simpa using WithLp.norm_fst_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (p, q))
  have hq :
      ‖q‖ ≤ ‖WithLp.toLp 2 (p, q)‖ := by
    simpa using WithLp.norm_snd_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (p, q))
  linarith

/-- Helper for Chapter12 Lemma 12.1.5: when stage `k` accepts the full step `α_k = 1`, the
actual successor scalar error sum is bounded by the stacked full-step trial-pair error at the
same stage. -/
private lemma actualErrorSum_le_twoTrialPairNorm_of_stepSizeEqOne
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hFullStep : method.stepSizeAt k = 1) :
    ‖method.iterate (k + 1) - xStar‖ + ‖method.multiplier (k + 1) - lambdaStar‖ ≤
      2 * ‖WithLp.toLp 2
        ( method.iterate k + method.pointDirection k - xStar
        , method.multiplier k + method.multiplierDirection k - lambdaStar )‖ := by
  have hSucc :
      method.primalDualIterate (k + 1) =
        ( method.iterate k + method.pointDirection k
        , method.multiplier k + method.multiplierDirection k ) :=
    primalDualIterateSucc_eq_addDirections_of_stepSizeEqOne
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk hNotTerminated hFullStep
  have hPairEq :
      WithLp.toLp 2
          (method.iterate (k + 1) - xStar, method.multiplier (k + 1) - lambdaStar) =
        WithLp.toLp 2
          ( method.iterate k + method.pointDirection k - xStar
          , method.multiplier k + method.multiplierDirection k - lambdaStar ) := by
    -- Rewrite the actual successor pair through the accepted full-step trial pair.
    simpa [LagrangeNewtonMethod.primalDualIterate_eq] using
      congrArg
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          WithLp.toLp 2 (z.1 - xStar, z.2 - lambdaStar))
        hSucc
  calc
    ‖method.iterate (k + 1) - xStar‖ + ‖method.multiplier (k + 1) - lambdaStar‖
        ≤ 2 *
            ‖WithLp.toLp 2
                (method.iterate (k + 1) - xStar, method.multiplier (k + 1) - lambdaStar)‖ := by
              -- Compare the scalar error sum with the stacked successor error norm first.
              simpa using
                pairErrorSum_le_twoPairNorm
                  method xStar lambdaStar problem hMethod hObjectiveContDiffOn
                  hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
                  hSecondOrderSufficient
                  (method.iterate (k + 1) - xStar)
                  (method.multiplier (k + 1) - lambdaStar)
    _ = 2 *
          ‖WithLp.toLp 2
              ( method.iterate k + method.pointDirection k - xStar
              , method.multiplier k + method.multiplierDirection k - lambdaStar )‖ := by
          rw [hPairEq]

/-- Helper for Chapter12 Lemma 12.1.5: once the full-step trial-pair error already satisfies the
textbook mixed-order bound and Step 3 eventually accepts `α_k = 1`, the actual successor scalar
error sum satisfies the same asymptotic estimate. -/
private lemma actualErrorSum_succ_isBigO_of_trialPairError
    (hTrialPair :
      (fun k ↦
        ‖WithLp.toLp 2
            ( method.iterate k + method.pointDirection k - xStar
            , method.multiplier k + method.multiplierDirection k - lambdaStar )‖) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖)))
    (hEventuallyFullStep : ∀ᶠ k in atTop, method.stepSizeAt k = 1)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    (fun k ↦
      ‖method.iterate (k + 1) - xStar‖ +
        ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  have hActualVsTrial :
      (fun k ↦
        ‖method.iterate (k + 1) - xStar‖ +
          ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
        (fun k ↦
          ‖WithLp.toLp 2
              ( method.iterate k + method.pointDirection k - xStar
              , method.multiplier k + method.multiplierDirection k - lambdaStar )‖) := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 1, hEventuallyFullStep] with k hk hStep
    have hBound :
        ‖method.iterate (k + 1) - xStar‖ + ‖method.multiplier (k + 1) - lambdaStar‖ ≤
          2 * ‖WithLp.toLp 2
              ( method.iterate k + method.pointDirection k - xStar
              , method.multiplier k + method.multiplierDirection k - lambdaStar )‖ :=
      actualErrorSum_le_twoTrialPairNorm_of_stepSizeEqOne
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk (hNoTermination k hk)
        hStep
    -- Convert the pointwise full-step comparison into the scalar `=O` statement.
    simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (norm_nonneg _)] using hBound
  -- Finish by composing the pointwise full-step reduction with the assumed trial-pair estimate.
  exact hActualVsTrial.trans hTrialPair

/-- Helper for Chapter12 Lemma 12.1.5: if the full-step sufficient-decrease test at `α = 1`
holds eventually on an active run, then the accepted Step-3 step size is eventually `1`. -/
private lemma eventually_stepSizeAt_eq_one_of_eventuallyFullStepDecrease
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hFullStepDecrease :
      ∀ᶠ k in atTop,
        lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate k)
          (method.multiplier k)
          (method.pointDirection k)
          (method.multiplierDirection k)
          1) :
    ∀ᶠ k in atTop, method.stepSizeAt k = 1 := by
  -- On the active tail, any positive quartering count would force the initial full step to be
  -- rejected, so eventual acceptance at `α = 1` collapses the accepted count to `0`.
  filter_upwards [eventually_ge_atTop 1, hFullStepDecrease] with k hk hDecrease
  have hNotTerminated : ¬ method.terminatedAt k :=
    hNoTermination k hk
  by_cases hQuarteringZero : method.quarteringCount k = 0
  · -- Zero quarterings are definitionally the full step.
    rw [LagrangeNewtonMethod.stepSizeAt_eq, hQuarteringZero, lagrangeNewtonStepSize_eq]
    norm_num
  · have hQuarteringPos : 0 < method.quarteringCount k :=
      Nat.pos_iff_ne_zero.mpr hQuarteringZero
    have hRejectedZero :
        ¬ lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate k)
          (method.multiplier k)
          (method.pointDirection k)
          (method.multiplierDirection k)
          (lagrangeNewtonStepSize 0) := by
      simpa using
        method.minimal_quarteringCount hk hNotTerminated hQuarteringPos
    have hFalse : False := by
      apply hRejectedZero
      simpa [lagrangeNewtonStepSize_eq] using hDecrease
    exact False.elim hFalse

/-- Helper for Chapter12 Lemma 12.1.5: once the objective and constraint coordinates are `C²` at
`x`, the signed residual splits into the frozen-`lambdaStar` primal slice plus the centered
Jacobian-action correction. -/
private lemma signedResidualState_normalForm_of_contDiffAt
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    signedLagrangeNewtonResidualState problem (x, lam) =
      ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
      , -problem.constraintVector x ) +
        ( -Matrix.toEuclideanLin (problem.constraintGradientMatrix x) (lam - lambdaStar)
        , (0 : LagrangeNewtonMultiplier m) ) := by
  have hGradientEq :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x =
        gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lambdaStar :=
    gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
      (problem := problem)
      (x := x)
      (lam := lambdaStar)
      hObjectiveC2 hConstraintC2
  -- Rewrite the upper residual block through the frozen-`lambdaStar` Lagrangian gradient, then
  -- separate the centered multiplier correction using the linearity of `A(x)`.
  ext
  · rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq]
    rw [hGradientEq]
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq]

/-- Helper for Chapter12 Lemma 12.1.5: the full signed-residual state derivative at
`(xStar, lambdaStar)` is the sum of the frozen-multiplier primal-slice derivative and the
centered multiplier-action derivative. -/
private def signedResidualStateRootDerivative :
    (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
  let pointSliceDerivative :
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    (((fderiv ℝ
        (fun x : LagrangeNewtonPoint n ↦
          gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        xStar).prod
      (-fderiv ℝ problem.constraintVector xStar)).comp
        (ContinuousLinearMap.fst ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)))
  let centeredActionDerivative :
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    (((-centeredConstraintActionUpperDerivative xStar problem)).prod
      (0 :
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
          LagrangeNewtonMultiplier m))
  pointSliceDerivative + centeredActionDerivative

/-- Helper for Chapter12 Lemma 12.1.5: near `(xStar, lambdaStar)`, the signed residual state is
the sum of the frozen-multiplier primal slice and the centered multiplier-action correction, so
its Fréchet derivative is the packaged root KKT map `signedResidualStateRootDerivative`. -/
private lemma signedResidualState_hasFDerivAt_root :
    HasFDerivAt
      (signedLagrangeNewtonResidualState problem)
      (signedResidualStateRootDerivative xStar lambdaStar problem)
      (xStar, lambdaStar) := by
  let pointSlice :
      LagrangeNewtonPoint n × LagrangeNewtonMultiplier m →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun z ↦
      ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) z.1
      , -problem.constraintVector z.1 )
  let correction :
      LagrangeNewtonPoint n × LagrangeNewtonMultiplier m →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun z ↦
      ( -Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) (z.2 - lambdaStar)
      , (0 : LagrangeNewtonMultiplier m) )
  let pointSliceDerivative :
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    (((fderiv ℝ
        (fun x : LagrangeNewtonPoint n ↦
          gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        xStar).prod
      (-fderiv ℝ problem.constraintVector xStar)).comp
        (ContinuousLinearMap.fst ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)))
  let correctionDerivative :
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    (((-centeredConstraintActionUpperDerivative xStar problem)).prod
      (0 :
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
          LagrangeNewtonMultiplier m))
  have hPointSlice :
      HasFDerivAt pointSlice pointSliceDerivative (xStar, lambdaStar) := by
    -- Differentiate the frozen-multiplier primal slice after projecting the state to `x`.
    change
      HasFDerivAt
        ((fun x : LagrangeNewtonPoint n ↦
            ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
            , -problem.constraintVector x )) ∘ Prod.fst)
        pointSliceDerivative
        (xStar, lambdaStar)
    simpa [pointSliceDerivative, Function.comp] using
      (lagrangianGradientAndNegConstraint_hasFDerivAt_rootPointSlice
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).comp
        (xStar, lambdaStar)
        (ContinuousLinearMap.fst ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)).hasFDerivAt
  have hCorrection :
      HasFDerivAt correction correctionDerivative (xStar, lambdaStar) := by
    -- Differentiate the centered multiplier-action correction separately so the `x`-variation
    -- only appears through the already packaged little-`o` argument.
    simpa [correction, correctionDerivative] using
      ((centeredConstraintActionUpper_hasFDerivAt_root
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).neg).prodMk
        (hasFDerivAt_const
          (x := (xStar, lambdaStar))
          (c := (0 : LagrangeNewtonMultiplier m)))
  have hModel :
      HasFDerivAt
        (fun z ↦ pointSlice z + correction z)
        (pointSliceDerivative + correctionDerivative)
        (xStar, lambdaStar) :=
    hPointSlice.add hCorrection
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hBallObjectiveC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hBallConstraintC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hEventuallyObjective :
      ∀ᶠ z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in nhds (xStar, lambdaStar),
        z.1 ∈ Metric.ball xStar rObjective := by
    exact
      (continuous_fst.continuousAt :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
          (xStar, lambdaStar)).tendsto
        (Metric.ball_mem_nhds xStar hrObjective)
  have hEventuallyConstraint :
      ∀ᶠ z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in nhds (xStar, lambdaStar),
        z.1 ∈ Metric.ball xStar rConstraint := by
    exact
      (continuous_fst.continuousAt :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
          (xStar, lambdaStar)).tendsto
        (Metric.ball_mem_nhds xStar hrConstraint)
  have hEventuallyEq :
      (fun z ↦ pointSlice z + correction z) =ᶠ[nhds (xStar, lambdaStar)]
        signedLagrangeNewtonResidualState problem := by
    filter_upwards [hEventuallyObjective, hEventuallyConstraint] with z hzObjective hzConstraint
    have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective z.1 := by
      exact
        (hBallObjectiveC3.contDiffAt (Metric.isOpen_ball.mem_nhds hzObjective)).of_le
          (by norm_num)
    have hConstraintVectorC3 :
        ContDiffAt ℝ 3 problem.constraintVector z.1 :=
      hBallConstraintC3.contDiffAt (Metric.isOpen_ball.mem_nhds hzConstraint)
    have hConstraintC2 :
        ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) z.1 := by
      intro i
      exact
        (constraintContDiffAt_of_constraintVectorContDiffAt
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
          hConstraintVectorC3 i).of_le (by norm_num)
    -- Replace the model sum by the actual signed residual once the local `C³` hypotheses hold.
    simpa [pointSlice, correction] using
      (signedResidualState_normalForm_of_contDiffAt
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
        z.1 z.2 hObjectiveC2 hConstraintC2).symm
  -- Package the derivative in the model normal form, then rewrite back to the signed-residual
  -- owner and finally to the canonical root-derivative name.
  refine (hModel.congr_of_eventuallyEq hEventuallyEq.symm).congr_fderiv ?_
  simp [pointSliceDerivative, correctionDerivative, signedResidualStateRootDerivative]

/-- Helper for Chapter12 Lemma 12.1.5: applying the frozen-`lambdaStar` primal-slice derivative
to a primal error `p` yields the root Hessian action together with the signed constraint
linearization block. -/
private lemma signedResidualStateRootPointSlice_apply
    (p : LagrangeNewtonPoint n) :
    (((fderiv ℝ
        (fun x : LagrangeNewtonPoint n ↦
          gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        xStar).prod
      (-fderiv ℝ problem.constraintVector xStar)) p) =
      ( Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          p
      , -(fderiv ℝ problem.constraintVector xStar p) ) := by
  -- Evaluate the product derivative componentwise and rewrite the upper block through the root
  -- Hessian matrix action.
  have hUpper :
      fderiv ℝ
          (fun x : LagrangeNewtonPoint n ↦
            gradient (fun y ↦ problem.lagrangian y lambdaStar) x)
          xStar
          p =
        Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          p := by
    have hFDerivEq :
        fderiv ℝ
            (fun x : LagrangeNewtonPoint n ↦
              gradient (fun y ↦ problem.lagrangian y lambdaStar) x)
            xStar =
          hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar :=
      (lagrangianGradient_hasFDerivAt_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).fderiv
    simpa [hFDerivEq] using
      lagrangianHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p
  -- The lower block is already the negated derivative of the constraint vector.
  ext <;> simp [hUpper]

/-- Helper for Chapter12 Lemma 12.1.5: the derivative of `constraintVector` at `xStar` is the
transpose Jacobian action `p ↦ A(xStar)ᵀ p`. -/
private lemma constraintVector_fderiv_apply_eq_constraintGradientTranspose
    (p : LagrangeNewtonPoint n) :
    fderiv ℝ problem.constraintVector xStar p =
      WithLp.toLp 2 ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) := by
  -- Evaluate the packaged derivative once and compare every coordinate with the scalar
  -- Fréchet derivative of the corresponding equality constraint.
  have hFDerivEq :
      fderiv ℝ problem.constraintVector xStar =
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) xStar)) :=
    (constraintVector_hasFDerivAt_at_xStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient).fderiv
  ext i
  have hApplied :
      (fderiv ℝ problem.constraintVector xStar p).ofLp i =
        fderiv ℝ (problem.constraint i) xStar p := by
    -- Rewrite the vector derivative through the packaged coordinate derivative.
    simpa [hFDerivEq, ContinuousLinearMap.comp_apply, EqualityConstrainedProblem.constraintVector]
      using congrArg
        (fun A : LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonMultiplier m ↦ (A p).ofLp i)
        hFDerivEq
  calc
    (fderiv ℝ problem.constraintVector xStar p).ofLp i =
        fderiv ℝ (problem.constraint i) xStar p :=
      hApplied
    _ =
        inner ℝ (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar) p := by
          rw [← inner_gradient_left]
    _ = dotProduct p.ofLp
          (fun row : Fin n ↦
            @gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) xStar row) := by
          rw [dotProduct, PiLp.inner_apply]
          simp [mul_comm]
    _ = ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) i := by
          simp [Matrix.mulVec, dotProduct,
            EqualityConstrainedProblem.constraintGradientMatrix_apply, mul_comm]

/-- Helper for Chapter12 Lemma 12.1.5: the full root derivative of the signed residual state is
exactly the frozen root KKT operator written on the product state space. -/
private lemma signedResidualStateRootDerivative_apply
    (p : LagrangeNewtonPoint n)
    (v : LagrangeNewtonMultiplier m) :
    signedResidualStateRootDerivative xStar lambdaStar problem (p, v) =
      ( Matrix.toEuclideanLin
          (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
          p -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) v
      , -(WithLp.toLp 2 ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp)) ) := by
  -- Unfold the packaged derivative, evaluate the primal-slice and multiplier-slice pieces, and
  -- rewrite the lower block through the transpose Jacobian action.
  have hPointSlice :
      (((fderiv ℝ
          (fun x : LagrangeNewtonPoint n ↦
            gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
          xStar).prod
        (-fderiv ℝ problem.constraintVector xStar))
          p) =
        ( Matrix.toEuclideanLin
            (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
            p
        , -(fderiv ℝ problem.constraintVector xStar p) ) :=
    signedResidualStateRootPointSlice_apply
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p
  have hConstraint :
      fderiv ℝ problem.constraintVector xStar p =
        WithLp.toLp 2 ((problem.constraintGradientMatrix xStar).transpose.mulVec p.ofLp) :=
    constraintVector_fderiv_apply_eq_constraintGradientTranspose
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p
  -- The centered multiplier-action derivative contributes only `A(xStar) v` to the upper block.
  ext <;>
    simp [signedResidualStateRootDerivative, centeredConstraintActionUpperDerivative,
      hPointSlice, hConstraint, ContinuousLinearMap.comp_apply, sub_eq_add_neg]

/-- Helper for Chapter12 Lemma 12.1.5: the root derivative of the signed residual state has
trivial kernel, because it is the frozen root KKT matrix on the product state space. -/
private lemma signedResidualStateRootDerivative_injective :
    Function.Injective (signedResidualStateRootDerivative xStar lambdaStar problem) := by
  intro z₁ z₂ hEq
  let p : LagrangeNewtonPoint n := z₁.1 - z₂.1
  let v : LagrangeNewtonMultiplier m := z₁.2 - z₂.2
  have hMapSub :
      signedResidualStateRootDerivative xStar lambdaStar problem (z₁ - z₂) =
        signedResidualStateRootDerivative xStar lambdaStar problem z₁ -
          signedResidualStateRootDerivative xStar lambdaStar problem z₂ := by
    simpa using
      (signedResidualStateRootDerivative xStar lambdaStar problem).map_sub z₁ z₂
  have hDiffEq : (p, v) = z₁ - z₂ := by
    -- Rewrite the explicit componentwise differences back to the product-space subtraction.
    ext <;> simp [p, v]
  have hZero :
      signedResidualStateRootDerivative xStar lambdaStar problem (p, v) = 0 := by
    -- Collapse equality of derivative images to equality of the image of the difference.
    calc
      signedResidualStateRootDerivative xStar lambdaStar problem (p, v) =
          signedResidualStateRootDerivative xStar lambdaStar problem (z₁ - z₂) := by
            rw [hDiffEq]
      _ =
          signedResidualStateRootDerivative xStar lambdaStar problem z₁ -
            signedResidualStateRootDerivative xStar lambdaStar problem z₂ := hMapSub
      _ = 0 := by simpa [hEq]
  have hSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        (hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) xStar)
        (problem.constraintGradientMatrix xStar)
        0
        0
        p
        v := by
    -- Rewrite the derivative kernel equation into the frozen root KKT system.
    rw [signedResidualStateRootDerivative_apply
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient p v] at hZero
    constructor
    · ext i
      exact congrArg (fun w : LagrangeNewtonPoint n ↦ w.ofLp i) (congrArg Prod.fst hZero)
    · ext i
      exact congrArg (fun w : LagrangeNewtonMultiplier m ↦ w.ofLp i) (congrArg Prod.snd hZero)
  rcases
      rootKktKernel_eq_zero
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hSystem with
    ⟨hp_zero, hv_zero⟩
  exact Prod.ext (sub_eq_zero.mp hp_zero) (sub_eq_zero.mp hv_zero)

/-- Helper for Chapter12 Lemma 12.1.5: the root derivative of the signed residual state is
invertible, because finite-dimensional injectivity upgrades to bijectivity. -/
private lemma signedResidualStateRootDerivative_isInvertible :
    (signedResidualStateRootDerivative xStar lambdaStar problem).IsInvertible := by
  -- Upgrade injectivity of the product-space root KKT operator to a continuous linear
  -- equivalence on the finite-dimensional state space.
  have hInj :
      Function.Injective (signedResidualStateRootDerivative xStar lambdaStar problem) :=
    signedResidualStateRootDerivative_injective
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hSurj :
      Function.Surjective (signedResidualStateRootDerivative xStar lambdaStar problem) :=
    LinearMap.surjective_of_injective
      (f := (signedResidualStateRootDerivative xStar lambdaStar problem).toLinearMap)
      hInj
  exact
    ⟨(LinearEquiv.ofBijective
        (signedResidualStateRootDerivative xStar lambdaStar problem).toLinearMap
        ⟨hInj, hSurj⟩).toContinuousLinearEquiv, rfl⟩

/-- Helper for Chapter12 Lemma 12.1.5: on any open set where a scalar field is `C³`, its
Euclidean gradient field is `C¹`. This is the neighborhood-level regularity input needed for the
Chapter 3 regular-zero package on the signed residual owner. -/
private lemma gradient_contDiffOn_of_contDiffOn
    {f : LagrangeNewtonPoint n → ℝ}
    {s : Set (LagrangeNewtonPoint n)}
    (hsOpen : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) :
    ContDiffOn ℝ 1 (gradient f) s := by
  -- Differentiate `f` once on the open set, then transport the derivative through the Riesz
  -- isometry that defines the Euclidean gradient.
  have hFDeriv :
      ContDiffOn ℝ 2 (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hsOpen (by norm_num)
  have hRiesz :
      ContDiff ℝ 2
        ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm :
          StrongDual ℝ (LagrangeNewtonPoint n) → LagrangeNewtonPoint n) :=
    LinearIsometryEquiv.contDiff
      ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)
  have hGradientOn :
      ContDiffOn ℝ 2 (gradient f) s := by
    change
      ContDiffOn ℝ 2
        (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘ fderiv ℝ f) s
    exact hRiesz.comp_contDiffOn hFDeriv
  exact hGradientOn.of_le (by norm_num)

omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: on any open set where a scalar field is `C³`, its
Euclidean gradient field is in fact `C²`. This is the precise regularity needed for the
current-point quadratic Taylor remainder on the frozen Lagrangian gradient. -/
private lemma gradient_contDiffOn_two_of_contDiffOn
    {f : LagrangeNewtonPoint n → ℝ}
    {s : Set (LagrangeNewtonPoint n)}
    (hsOpen : IsOpen s)
    (hf : ContDiffOn ℝ 3 f s) :
    ContDiffOn ℝ 2 (gradient f) s := by
  -- Differentiate `f` once on the open set, then transport the derivative through the Riesz
  -- isometry that defines the Euclidean gradient.
  have hFDeriv :
      ContDiffOn ℝ 2 (fderiv ℝ f) s :=
    hf.fderiv_of_isOpen hsOpen (by norm_num)
  have hRiesz :
      ContDiff ℝ 2
        ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm :
          StrongDual ℝ (LagrangeNewtonPoint n) → LagrangeNewtonPoint n) :=
    LinearIsometryEquiv.contDiff
      ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm)
  -- Keep the stronger `C²` regularity instead of truncating to `C¹`.
  change
    ContDiffOn ℝ 2
      (((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm) ∘ fderiv ℝ f) s
  exact hRiesz.comp_contDiffOn hFDeriv

omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: a point in the half-radius closed ball lies in the
interior of the original closed ball, so the larger closed ball is a genuine neighborhood of that
point. -/
private lemma closedBall_mem_nhds_of_mem_halfClosedBall
    {xCenter z : LagrangeNewtonPoint n}
    {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hz : z ∈ Metric.closedBall xCenter (ρ / 2)) :
    Metric.closedBall xCenter ρ ∈ nhds z := by
  rw [Metric.mem_nhds_iff]
  refine ⟨ρ / 2, by positivity, ?_⟩
  intro w hw
  rw [Metric.mem_ball] at hw
  rw [Metric.mem_closedBall] at hz ⊢
  have hlt : dist w xCenter < ρ := by
    calc
      dist w xCenter ≤ dist w z + dist z xCenter := dist_triangle _ _ _
      _ < ρ / 2 + ρ / 2 := by linarith
      _ = ρ := by ring
  exact hlt.le

omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: a `C²` map on a closed ball admits a uniform quadratic
current-point Taylor bound on the half-radius closed ball once its pointwise derivative is fixed
there. This packages the reusable closed-ball remainder pattern needed for both the frozen
Lagrangian-gradient slice and the constraint-vector slice. -/
private lemma linearizationError_le_mul_sq_on_closedBall
    {G : Type*}
    [NormedAddCommGroup G]
    [NormedSpace ℝ G]
    [FiniteDimensional ℝ G]
    {F : LagrangeNewtonPoint n → G}
    {A : LagrangeNewtonPoint n → LagrangeNewtonPoint n →L[ℝ] G}
    {xCenter : LagrangeNewtonPoint n}
    {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hFContDiffOn : ContDiffOn ℝ 2 F (Metric.closedBall xCenter ρ))
    (hDerivAt :
      ∀ ⦃x : LagrangeNewtonPoint n⦄,
        x ∈ Metric.closedBall xCenter (ρ / 2) →
          HasFDerivAt F (A x) x) :
    ∃ C > 0,
      ∀ {x y : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xCenter (ρ / 2) →
        y ∈ Metric.closedBall xCenter (ρ / 2) →
        ‖F y - F x - A x (y - x)‖ ≤ C * ‖y - x‖ ^ (2 : ℕ) := by
  let s : Set (LagrangeNewtonPoint n) := Metric.closedBall xCenter ρ
  let AWithin : LagrangeNewtonPoint n → LagrangeNewtonPoint n →L[ℝ] G :=
    fderivWithin ℝ F s
  let BWithin :
      LagrangeNewtonPoint n →
        ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ LagrangeNewtonPoint n) G :=
    iteratedFDerivWithin ℝ 1 F s
  have hsConvex : Convex ℝ s := by
    simpa [s] using convex_closedBall xCenter ρ
  have hsInterior : (interior s).Nonempty := by
    rw [show interior s = Metric.ball xCenter ρ by
      simpa [s] using interior_closedBall xCenter hρ_pos.ne']
    exact ⟨xCenter, Metric.mem_ball_self hρ_pos⟩
  have hsUnique : UniqueDiffOn ℝ s := by
    intro z hz
    exact uniqueDiffWithinAt_convex_of_isRCLikeNormedField hsConvex hsInterior (subset_closure hz)
  have hDiffOn : DifferentiableOn ℝ F s :=
    hFContDiffOn.differentiableOn (by norm_num)
  have hHasFDerivWithin :
      ∀ z ∈ s, HasFDerivWithinAt F (AWithin z) s z := by
    intro z hz
    exact (hDiffOn z hz).hasFDerivWithinAt
  have hSecondCont :
      ContinuousOn (iteratedFDerivWithin ℝ 2 F s) s :=
    hFContDiffOn.continuousOn_iteratedFDerivWithin (by norm_num) hsUnique
  rcases (isCompact_closedBall xCenter ρ).exists_bound_of_continuousOn hSecondCont with
    ⟨M, hM⟩
  let C : ℝ := max M 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  let Cnn : NNReal := ⟨C, hC_pos.le⟩
  have hBWithinDiffOn : DifferentiableOn ℝ BWithin s := by
    simpa [BWithin] using
      (hFContDiffOn.differentiableOn_iteratedFDerivWithin
        (by norm_num) hsUnique :
        DifferentiableOn ℝ (iteratedFDerivWithin ℝ 1 F s) s)
  have hBWithinBound :
      ∀ z ∈ s,
        ‖fderivWithin ℝ BWithin s z‖₊ ≤ Cnn := by
    intro z hz
    change ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 F s) s z‖ ≤ C
    rw [show
      ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 F s) s z‖ =
        ‖iteratedFDerivWithin ℝ 2 F s z‖ by
          simpa using
            (norm_fderivWithin_iteratedFDerivWithin :
              ‖fderivWithin ℝ (iteratedFDerivWithin ℝ 1 F s) s z‖ =
                ‖iteratedFDerivWithin ℝ 2 F s z‖)]
    exact (hM z hz).trans (le_max_left _ _)
  have hBWithinLip : LipschitzOnWith Cnn BWithin s :=
    hsConvex.lipschitzOnWith_of_nnnorm_fderivWithin_le hBWithinDiffOn hBWithinBound
  refine ⟨C, hC_pos, ?_⟩
  intro x y hx hy
  have hxS : x ∈ s := by
    dsimp [s]
    exact Metric.closedBall_subset_closedBall (by linarith) hx
  have hyS : y ∈ s := by
    dsimp [s]
    exact Metric.closedBall_subset_closedBall (by linarith) hy
  have hxInterior : s ∈ nhds x :=
    closedBall_mem_nhds_of_mem_halfClosedBall hρ_pos hx
  have hDerivWithinAt : HasFDerivWithinAt F (A x) s x :=
    (hDerivAt hx).hasFDerivWithinAt
  have hAeq : A x = AWithin x :=
    hsUnique.eq hxS hDerivWithinAt (hHasFDerivWithin x hxS)
  let u : Set (LagrangeNewtonPoint n) := segment ℝ x y
  have huConvex : Convex ℝ u := by
    simpa [u] using convex_segment x y
  have huSubset : u ⊆ s := by
    intro z hz
    exact hsConvex.segment_subset hxS hyS hz
  have hBound :
      ∀ z ∈ u, ‖AWithin z - AWithin x‖ ≤ C * ‖y - x‖ := by
    intro z hz
    have hLip := hBWithinLip.dist_le_mul z (huSubset hz) x hxS
    have hIteratedDist :
        dist (BWithin z) (BWithin x) = dist (AWithin z) (AWithin x) := by
      simpa [BWithin, AWithin] using
        (dist_iteratedFDerivWithin_one
          F
          F
          (hsUnique z (huSubset hz))
          (hsUnique x hxS) :
          dist
              (iteratedFDerivWithin ℝ 1 F s z)
              (iteratedFDerivWithin ℝ 1 F s x) =
            dist
              (fderivWithin ℝ F s z)
              (fderivWithin ℝ F s x))
    have hLip' : ‖BWithin z - BWithin x‖ ≤ (Cnn : ℝ) * ‖z - x‖ := by
      simpa [BWithin, dist_eq_norm, mul_comm, sub_eq_add_neg, norm_sub_rev] using hLip
    have hSeg : ‖z - x‖ ≤ ‖y - x‖ := by
      simpa [u] using norm_sub_le_of_mem_segment hz
    calc
      ‖AWithin z - AWithin x‖ = ‖BWithin z - BWithin x‖ := by
        simpa [dist_eq_norm, sub_eq_add_neg] using hIteratedDist.symm
      _ ≤ (Cnn : ℝ) * ‖z - x‖ := hLip'
      _ = C * ‖z - x‖ := by rfl
      _ ≤ C * ‖y - x‖ := by
        gcongr
  have hMeanValue :
      ‖F y - F x - AWithin x (y - x)‖ ≤ (C * ‖y - x‖) * ‖y - x‖ := by
    simpa using
      (huConvex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz ↦ (hHasFDerivWithin z (huSubset hz)).mono huSubset)
        hBound
        (by simpa [u] using left_mem_segment ℝ x y)
        (by simpa [u] using right_mem_segment ℝ x y) :
        ‖F y - F x - AWithin x (y - x)‖ ≤ (C * ‖y - x‖) * ‖y - x‖)
  -- Route correction: prove the quadratic remainder in the canonical within-derivative owner
  -- once, then rewrite the base-point derivative back to the requested pointwise derivative.
  calc
    ‖F y - F x - A x (y - x)‖ = ‖F y - F x - AWithin x (y - x)‖ := by
      rw [hAeq]
    _ ≤ (C * ‖y - x‖) * ‖y - x‖ := hMeanValue
    _ = C * ‖y - x‖ ^ (2 : ℕ) := by ring

omit method xStar hMethod hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto
  hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: at any point where the objective and each scalar
constraint are `C²`, the fixed-multiplier Lagrangian gradient has Fréchet derivative equal to the
canonical Hessian operator. -/
private lemma lagrangianGradient_hasFDerivAt_of_contDiffAt
    (lambdaStar : LagrangeNewtonMultiplier m)
    {x : LagrangeNewtonPoint n}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    HasFDerivAt
      (gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar))
      (hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
      x := by
  let lagrangianAt : LagrangeNewtonPoint n → ℝ := fun y ↦ problem.lagrangian y lambdaStar
  let e' : StrongDual ℝ (LagrangeNewtonPoint n) ≃L[ℝ] LagrangeNewtonPoint n :=
    (InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)).symm.toContinuousLinearEquiv
  have hLagrangianC2 : ContDiffAt ℝ 2 lagrangianAt x := by
    have hConstraintSumC2 :
        ContDiffAt ℝ 2
          (fun y : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lambdaStar i * problem.constraint i y)
          x := by
      -- Each scalar constraint stays `C²` at `x`, so the fixed weighted sum is also `C²`.
      refine ContDiffAt.sum ?_
      intro i _
      exact contDiffAt_const.mul (hConstraintC2 i)
    -- Assemble the objective and multiplier-weighted constraint sum into the Lagrangian.
    simpa [lagrangianAt, EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveC2.sub hConstraintSumC2
  have hFDerivC1 : ContDiffAt ℝ 1 (fderiv ℝ lagrangianAt) x :=
    hLagrangianC2.fderiv_right (by norm_num)
  have hfd :
      HasFDerivAt (fderiv ℝ lagrangianAt) (fderiv ℝ (fderiv ℝ lagrangianAt) x) x :=
    hFDerivC1.differentiableAt (by norm_num) |>.hasFDerivAt
  have hgrad := by
    -- Differentiate `fderiv` once and transport it through the Riesz equivalence defining
    -- `gradient`.
    simpa [gradient, Function.comp, e'] using ((e'.hasFDerivAt).comp x hfd)
  have hHessian :
      hessianAt lagrangianAt x = fderiv ℝ (gradient lagrangianAt) x := by
    -- Keep the derivative in the canonical `hessianAt` spelling used later.
    rw [hessianAt]
  have hTarget :
      (e'.toContinuousLinearMap ∘SL fderiv ℝ (fderiv ℝ lagrangianAt) x) =
        hessianAt lagrangianAt x := by
    exact
      (show fderiv ℝ (gradient lagrangianAt) x = _ from
      (show HasFDerivAt (gradient lagrangianAt) _ x from hgrad).fderiv).symm.trans
        hHessian.symm
  exact hgrad.congr_fderiv hTarget

omit method xStar hMethod hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto
  hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: the frozen-multiplier Lagrangian gradient derivative
written in the explicit owner spelling used by the frozen current-base Taylor estimate is still
the canonical Hessian operator. -/
private lemma frozenLagrangianGradient_hasFDerivAt_of_contDiffAt
    (lambdaStar : LagrangeNewtonMultiplier m)
    {x : LagrangeNewtonPoint n}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    HasFDerivAt
      (fun y : LagrangeNewtonPoint n ↦
        gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar) y)
      (hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
      x := by
  -- Repackage the generic derivative lemma in the explicit owner spelling used later by the
  -- frozen upper-block Taylor remainder.
  simpa using
    (lagrangianGradient_hasFDerivAt_of_contDiffAt
      (problem := problem)
      (lambdaStar := lambdaStar)
      (x := x)
      hObjectiveC2
      hConstraintC2)

/-- Helper for Chapter12 Lemma 12.1.5: pointwise `C²` data at `x` yields a neighborhood on which
the frozen-multiplier Lagrangian gradient agrees with the objective gradient minus the
multiplier-weighted constraint-gradient sum. -/
private lemma gradientLagrangian_eventuallyEq_sub_constraintGradientSum_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    (fun y : LagrangeNewtonPoint n ↦
      gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y) =ᶠ[nhds x]
      (fun y : LagrangeNewtonPoint n ↦
        gradient problem.objective y -
          ∑ i : Fin m, lam i • gradient (problem.constraint i) y) := by
  have hConstraintVectorC2 :
      ContDiffAt ℝ 2 problem.constraintVector x := by
    refine contDiffAt_piLp' (p := (2 : ENNReal)) ?_
    intro i
    simpa [EqualityConstrainedProblem.constraintVector] using hConstraintC2 i
  have hObjectiveLocal :
      ∃ s ∈ nhds x, ContDiffOn ℝ 2 problem.objective s :=
    hObjectiveC2.contDiffOn (m := 2) (le_rfl) (by
      intro hTop
      simp at hTop)
  have hConstraintLocal :
      ∃ s ∈ nhds x, ContDiffOn ℝ 2 problem.constraintVector s :=
    hConstraintVectorC2.contDiffOn (m := 2) (le_rfl) (by
      intro hTop
      simp at hTop)
  rcases hObjectiveLocal with ⟨sObjective, hsObjectiveNhd, hsObjectiveC2⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  have hObjectiveBallC2 :
      ContDiffOn ℝ 2 problem.objective (Metric.ball x rObjective) :=
    hsObjectiveC2.mono hballObjective
  rcases hConstraintLocal with ⟨sConstraint, hsConstraintNhd, hsConstraintC2⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with
    ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hConstraintBallC2 :
      ContDiffOn ℝ 2 problem.constraintVector (Metric.ball x rConstraint) :=
    hsConstraintC2.mono hballConstraint
  filter_upwards [Metric.ball_mem_nhds x hrObjective, Metric.ball_mem_nhds x hrConstraint] with
      y hyObjective hyConstraint
  have hObjectiveAt : ContDiffAt ℝ 2 problem.objective y :=
    hObjectiveBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hyObjective)
  have hConstraintVectorAt : ContDiffAt ℝ 2 problem.constraintVector y :=
    hConstraintBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hyConstraint)
  have hConstraintAt :
      ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) y := by
    intro i
    have hApply :
        ContDiffAt ℝ 2 (fun v : LagrangeNewtonMultiplier m ↦ v i) (problem.constraintVector y) :=
      (contDiffAt_piLp 2).1 contDiffAt_id i
    change
      ContDiffAt ℝ 2
        (((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector))
        y
    simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
      hApply.comp y hConstraintVectorAt
  -- Enter the local `C²` ball once and rewrite the frozen-multiplier Lagrangian gradient there.
  have hGradientEq :
      gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y =
        gradient problem.objective y -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix y) lam :=
    gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
      (problem := problem)
      (x := y)
      (lam := lam)
      hObjectiveAt
      hConstraintAt
  have hConstraintAction :
      Matrix.toEuclideanLin (problem.constraintGradientMatrix y) lam =
        ∑ i : Fin m, lam i • gradient (problem.constraint i) y := by
    simpa [EqualityConstrainedProblem.constraintGradientCombination_eq] using
      constraintGradientMatrix_mul_eq_constraintGradientCombination
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn)
        (hConstraintContDiffOn := hConstraintContDiffOn)
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        y lam
  simpa [hConstraintAction] using hGradientEq

/-- Helper for Chapter12 Lemma 12.1.5: with only pointwise `C²` data at `x`, the
Lagrangian Hessian action still splits into the objective Hessian action minus the
multiplier-weighted sum of the constraint Hessian actions. -/
private lemma lagrangianHessianAction_eq_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {d : LagrangeNewtonPoint n}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    Matrix.toEuclideanLin
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
        d =
      Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
        ∑ i : Fin m, lam i • Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d := by
  let lagrangianGrad : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    fun y : LagrangeNewtonPoint n ↦
      gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y
  let objectiveGrad : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    fun y : LagrangeNewtonPoint n ↦ gradient problem.objective y
  let constraintGradSum : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    ∑ i : Fin m, fun y : LagrangeNewtonPoint n ↦ lam i • gradient (problem.constraint i) y
  let rhsGrad : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    fun y : LagrangeNewtonPoint n ↦ objectiveGrad y - constraintGradSum y
  have hGradEventuallyEq :
      lagrangianGrad =ᶠ[nhds x] rhsGrad := by
    -- Route correction: use the local `C²` neighborhood forced by `ContDiffAt`, rather than the
    -- invalid global function equality from a pointwise hypothesis, and unfold the local owners
    -- explicitly instead of forcing a brittle `change` step.
    simpa [lagrangianGrad, rhsGrad, constraintGradSum] using
      gradientLagrangian_eventuallyEq_sub_constraintGradientSum_of_contDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn)
        (hConstraintContDiffOn := hConstraintContDiffOn)
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (lam := lam)
        hObjectiveC2
        hConstraintC2
  have hLagFDeriv :
      HasFDerivAt lagrangianGrad
        ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x))
        x := by
    have hConstraintSumC2 :
        ContDiffAt ℝ 2
          (fun y : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lam i * problem.constraint i y) x := by
      -- A finite fixed-multiplier sum preserves the local `C²` regularity of each constraint.
      refine ContDiffAt.sum ?_
      intro i _
      exact contDiffAt_const.mul (hConstraintC2 i)
    have hLagrangianC2 :
        ContDiffAt ℝ 2 (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x := by
      -- Reassemble the objective minus weighted constraints directly at the current point.
      simpa [EqualityConstrainedProblem.lagrangian_eq] using hObjectiveC2.sub hConstraintSumC2
    -- Differentiate the pointwise frozen-multiplier Lagrangian gradient directly.
    simpa [lagrangianGrad] using
      gradient_hasFDerivAt_hessianMatrix
        (f := fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
        (x := x)
        hLagrangianC2
  have hConstraintSumFDeriv :
      HasFDerivAt constraintGradSum
        (∑ i : Fin m,
          lam i •
            ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
              (hessianMatrixAt (problem.constraint i) x)))
        x := by
    -- Differentiate the weighted constraint-gradient sum one coordinate at a time.
    simpa [constraintGradSum] using
      (HasFDerivAt.sum
        (u := Finset.univ)
        (A := fun i : Fin m ↦ fun y : LagrangeNewtonPoint n ↦ lam i • gradient (problem.constraint i) y)
        (A' := fun i : Fin m ↦
          lam i •
            ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
              (hessianMatrixAt (problem.constraint i) x)))
        (x := x) (by
          intro i _
          exact
            (gradient_hasFDerivAt_hessianMatrix
              (f := problem.constraint i)
              (x := x)
              (hConstraintC2 i)).const_smul (lam i)))
  have hRhsFDeriv :
      HasFDerivAt rhsGrad
        (((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
            (hessianMatrixAt problem.objective x)) -
          ∑ i : Fin m,
            lam i •
              ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
                (hessianMatrixAt (problem.constraint i) x)))
        x := by
    have hObjectiveFDeriv :
        HasFDerivAt objectiveGrad
          (((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
              (hessianMatrixAt problem.objective x)))
          x := by
      -- Normalize the objective-gradient derivative to the explicit `LagrangeNewtonPoint` owner.
      simpa [objectiveGrad] using
        (gradient_hasFDerivAt_hessianMatrix
          (f := problem.objective)
          (x := x)
          hObjectiveC2)
    -- Assemble the objective Hessian action and the weighted constraint Hessian sum in the exact
    -- `rhsGrad` owner first, so `HasFDerivAt.sub` does not elaborate the codomain through a
    -- different `PiLp`/`WithLp` spelling before the final simplification.
    have hSub :
        HasFDerivAt (fun y : LagrangeNewtonPoint n ↦ objectiveGrad y - constraintGradSum y)
          (((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
              LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
              (hessianMatrixAt problem.objective x)) -
            ∑ i : Fin m,
              lam i •
                ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                  LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
                  (hessianMatrixAt (problem.constraint i) x)))
          x := by
      exact hObjectiveFDeriv.sub hConstraintSumFDeriv
    simpa [rhsGrad] using hSub
  have hLagFDeriv' :
      HasFDerivAt rhsGrad
        ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x))
        x := by
    -- Transport the derivative to the normalized gradient owner.
    exact hLagFDeriv.congr_of_eventuallyEq hGradEventuallyEq.symm
  have hCLMEq :
      ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
          LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)) =
        (((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
            LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
            (hessianMatrixAt problem.objective x)) -
          ∑ i : Fin m,
            lam i •
              ((Matrix.toEuclideanCLM : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n)
                (hessianMatrixAt (problem.constraint i) x))) := by
    -- The two pointwise derivative computations identify the same Hessian operator.
    exact hLagFDeriv'.unique hRhsFDeriv
  -- Evaluate the operator identity on the chosen direction and return to matrix actions.
  simpa [hessianAt_apply_eq_toEuclideanLin_hessianMatrixAt] using
    congrArg (fun T : LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n ↦ T d) hCLMEq

/-- Helper for Chapter12 Lemma 12.1.5: at any point where each scalar constraint is `C²`, the
packed equality-constraint vector has the expected Fréchet derivative. -/
private lemma constraintVector_hasFDerivAt_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    HasFDerivAt
      problem.constraintVector
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
        (ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) x))
      x := by
  let coordDeriv : LagrangeNewtonPoint n →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) x
  have hCoord :
      HasFDerivAt (fun y : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i y)
        coordDeriv x := by
    -- Differentiate the packed coordinate family one scalar constraint at a time.
    rw [hasFDerivAt_pi]
    intro i
    exact (hConstraintC2 i).differentiableAt (by norm_num) |>.hasFDerivAt
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦ problem.constraint i x) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i x)
  -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging.
  change HasFDerivAt
    (((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
        fun y : LagrangeNewtonPoint n ↦ fun i : Fin m ↦ problem.constraint i y))
    (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
      coordDeriv)
    x
  simpa [Function.comp, coordDeriv, EqualityConstrainedProblem.constraintVector] using
    hToLp.comp x hCoord

/-- Helper for Chapter12 Lemma 12.1.5: at any point where each scalar constraint is `C²`, the
Fréchet derivative of `constraintVector` is the transpose Jacobian action. -/
private lemma constraintVector_fderiv_apply_eq_constraintGradientTranspose_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x)
    (p : LagrangeNewtonPoint n) :
    fderiv ℝ problem.constraintVector x p =
      WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp) := by
  have hFDerivEq :
      fderiv ℝ problem.constraintVector x =
        (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
          (ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) x)) :=
    by
      have hBase :
          HasFDerivAt problem.constraintVector
            ((((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap).comp
              (ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) x)))
            x :=
        constraintVector_hasFDerivAt_of_contDiffAt
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn)
          (hConstraintContDiffOn := hConstraintContDiffOn)
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
          (x := x)
          (hConstraintC2 := hConstraintC2)
      exact hBase.fderiv
  ext i
  have hApplied :
      (fderiv ℝ problem.constraintVector x p).ofLp i =
        fderiv ℝ (problem.constraint i) x p := by
    -- Rewrite the vector derivative through the packaged coordinate derivative.
    simpa [hFDerivEq, ContinuousLinearMap.comp_apply, EqualityConstrainedProblem.constraintVector]
      using congrArg
        (fun A : LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonMultiplier m ↦ (A p).ofLp i)
        hFDerivEq
  calc
    (fderiv ℝ problem.constraintVector x p).ofLp i =
        fderiv ℝ (problem.constraint i) x p :=
      hApplied
    _ =
        inner ℝ (@gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) x) p := by
          rw [← inner_gradient_left]
    _ = dotProduct p.ofLp
          (fun row : Fin n ↦
            @gradient ℝ (LagrangeNewtonPoint n) _ _ _ _ (problem.constraint i) x row) := by
          rw [dotProduct, PiLp.inner_apply]
          simp [mul_comm]
    _ = ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp) i := by
          simp [Matrix.mulVec, dotProduct,
            EqualityConstrainedProblem.constraintGradientMatrix_apply, mul_comm]

/-- Helper for Chapter12 Lemma 12.1.5: if the objective and scalar constraints are `C²` at `x`,
then the frozen-multiplier Lagrangian is also `C²` at `x`. -/
private lemma lagrangianContDiffAt_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    ContDiffAt ℝ 2 (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x := by
  have hConstraintSumC2 :
      ContDiffAt ℝ 2
        (fun y : LagrangeNewtonPoint n ↦ ∑ i : Fin m, lam i * problem.constraint i y) x := by
    -- A finite fixed-multiplier sum preserves the local `C²` regularity of each constraint.
    refine ContDiffAt.sum ?_
    intro i _
    exact contDiffAt_const.mul (hConstraintC2 i)
  -- Reassemble the objective minus weighted constraints into the source Lagrangian owner.
  simpa [EqualityConstrainedProblem.lagrangian_eq] using hObjectiveC2.sub hConstraintSumC2

/-- Helper for Chapter12 Lemma 12.1.5: fixing a base multiplier `lam0`, the live signed residual
at `(x, lam)` is the frozen-`lam0` primal slice plus the centered multiplier correction
`-A(x) (lam - lam0)`. This isolates the live normal form from the larger derivative/KKT
transport. -/
private lemma signedResidualState_eq_livePointSlice_add_correction_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam0 lam : LagrangeNewtonMultiplier m}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam0) x
    , -problem.constraintVector x ) +
      ( -Matrix.toEuclideanLin (problem.constraintGradientMatrix x) (lam - lam0)
      , (0 : LagrangeNewtonMultiplier m) ) =
      signedLagrangeNewtonResidualState problem (x, lam) := by
  have hGradientEq :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam0) x =
        gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam0 :=
    gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
      (problem := problem)
      (x := x)
      (lam := lam0)
      hObjectiveC2
      hConstraintC2
  have hAction :
      Matrix.toEuclideanLin (problem.constraintGradientMatrix x) (lam - lam0) =
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam0 := by
    simpa using
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix x) : _ →ₗ[ℝ] _).map_sub lam lam0
  have hFirst :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam0) x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) (lam - lam0) =
        gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
    rw [hGradientEq, hAction]
    abel_nf
  have hSecond :
      (-problem.constraintVector x : LagrangeNewtonMultiplier m) + 0 =
        (signedLagrangeNewtonResidualState problem (x, lam)).2 := by
    simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq]
  -- Assemble the two normalized blocks into the exact live signed-residual owner.
  refine Prod.ext ?_ ?_
  · calc
      (( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam0) x
        , -problem.constraintVector x ) +
          ( -Matrix.toEuclideanLin (problem.constraintGradientMatrix x) (lam - lam0)
          , (0 : LagrangeNewtonMultiplier m) )).1 =
          gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam0) x -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix x) (lam - lam0) := by
              simp [sub_eq_add_neg]
      _ =
          gradient problem.objective x -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := hFirst
  · simpa using hSecond

/-- Helper for Chapter12 Lemma 12.1.5: along an affine primal ray, the constraint vector has the
expected derivative under only pointwise `C²` hypotheses at the base point. -/
private lemma constraintVectorAlongRay_hasDerivAt_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {δx : LagrangeNewtonPoint n}
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    HasDerivAt
      (fun t : ℝ ↦ problem.constraintVector (x + t • δx))
      (WithLp.toLp 2 fun i : Fin m ↦
        dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp)
      0 := by
  have hRay : HasDerivAt (fun t : ℝ ↦ x + t • δx) δx 0 := by
    -- The affine primal ray differentiates to the fixed direction `δx`.
    simpa [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const δx).const_add x
  have hLowerCoordinateDerivative :
      HasDerivAt
        (fun t : ℝ ↦ fun i : Fin m ↦ problem.constraint i (x + t • δx))
        (fun i : Fin m ↦
          dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp)
        0 := by
    -- Differentiate each scalar constraint along the ray and repackage the derivatives by `pi`.
    rw [hasDerivAt_pi]
    intro i
    have hConstraintGradient :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) x) x :=
      ((hConstraintC2 i).differentiableAt (by norm_num)).hasGradientAt
    have hConstraintGradientAtRayBase :
        HasFDerivAt
          (problem.constraint i)
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
              (gradient (problem.constraint i) x)))
          ((fun t : ℝ ↦ x + t • δx) 0) := by
      simpa using hConstraintGradient.hasFDerivAt
    have hComp :
        HasDerivAt
          ((problem.constraint i) ∘ fun t : ℝ ↦ x + t • δx)
          ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
              (gradient (problem.constraint i) x)) δx)
          0 :=
      hConstraintGradientAtRayBase.comp_hasDerivAt (0 : ℝ) hRay
    have hDerivEq :
        ((InnerProductSpace.toDual ℝ (LagrangeNewtonPoint n)
            (gradient (problem.constraint i) x)) δx) =
          dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp := by
      rw [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial]
    -- Replace the Riesz-dual evaluation by the source-facing dot-product spelling.
    convert hComp.congr_deriv hDerivEq using 1
    funext t
    rfl
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap)
        (fun i : Fin m ↦ problem.constraint i x) := by
    simpa using
      (PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i x) :
        HasFDerivAt
          (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
          ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap)
          (fun i : Fin m ↦ problem.constraint i x))
  have hToLpAtRayBase :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap)
        ((fun t : ℝ ↦ fun i : Fin m ↦ problem.constraint i (x + t • δx)) 0) := by
    simpa using hToLp
  -- Compose the coordinatewise ray derivative with the canonical `WithLp.toLp` packaging.
  change
    HasDerivAt
      (((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
        fun t : ℝ ↦ fun i : Fin m ↦ problem.constraint i (x + t • δx)))
      (WithLp.toLp 2 fun i : Fin m ↦
        dotProduct δx.ofLp (gradient (problem.constraint i) x).ofLp)
      0
  simpa using hToLpAtRayBase.comp_hasDerivAt (0 : ℝ) hLowerCoordinateDerivative

/-- Helper for Chapter12 Lemma 12.1.5: at any live stage `(x, lam)` with local `C²` data, the
Fréchet derivative of the signed residual state is exactly the current KKT action. This isolates
the current-point derivative/KKT identification so later Taylor and inverse-tail arguments can
rewrite `fderiv` applications without repeating the normal-form transport. -/
private lemma signedResidualStateFDeriv_apply_eq_currentKktAction_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x)
    (p : LagrangeNewtonPoint n)
    (v : LagrangeNewtonMultiplier m) :
    fderiv ℝ (signedLagrangeNewtonResidualState problem) (x, lam) (p, v) =
      ( Matrix.toEuclideanLin
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
          p -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) v
      , -(WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp)) ) := by
  let pointSlice :
      LagrangeNewtonPoint n × LagrangeNewtonMultiplier m →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun z ↦
      ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) z.1
      , -problem.constraintVector z.1 )
  let correction :
      LagrangeNewtonPoint n × LagrangeNewtonMultiplier m →
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    fun z ↦
      ( -Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) (z.2 - lam)
      , (0 : LagrangeNewtonMultiplier m) )
  let pointSliceDerivative :
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    (((fderiv ℝ
        (fun y : LagrangeNewtonPoint n ↦
          gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y)
        x).prod
      (-fderiv ℝ problem.constraintVector x)).comp
        (ContinuousLinearMap.fst ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)))
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
      ((Matrix.toEuclideanLin :
          Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
            (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n)).trans
        LinearMap.toContinuousLinearMap)
  let A : LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    matrixToCLM (problem.constraintGradientMatrix x)
  let correctionDerivative :
      (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    (((-(A.comp
          (ContinuousLinearMap.snd ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)))).prod
      (0 :
        (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) →L[ℝ]
          LagrangeNewtonMultiplier m)))
  have hPointSlice :
      HasFDerivAt pointSlice pointSliceDerivative (x, lam) := by
    have hUpper :
        HasFDerivAt
          (fun y : LagrangeNewtonPoint n ↦
            gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y)
          (fderiv ℝ
            (fun y : LagrangeNewtonPoint n ↦
              gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y)
            x)
          x := by
      -- Differentiate the live-multiplier Lagrangian gradient on the primal slice once.
      exact
        lagrangianGradient_hasFDerivAt_of_contDiffAt
          (problem := problem)
          (lambdaStar := lam)
          (x := x)
          hObjectiveC2
          hConstraintC2
    have hLower :
        HasFDerivAt
          problem.constraintVector
          (fderiv ℝ problem.constraintVector x)
          x := by
      -- Normalize the packaged constraint-vector derivative to the canonical `fderiv` owner.
      have hLowerBase :=
        constraintVector_hasFDerivAt_of_contDiffAt
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn)
          (hConstraintContDiffOn := hConstraintContDiffOn)
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
          (x := x)
          (hConstraintC2 := hConstraintC2)
      exact hLowerBase.congr_fderiv hLowerBase.fderiv.symm
    -- Differentiate the live point slice and then pull it back along the first projection.
    change
      HasFDerivAt
        ((fun y : LagrangeNewtonPoint n ↦
            ( gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y
            , -problem.constraintVector y )) ∘ Prod.fst)
        pointSliceDerivative
        (x, lam)
    simpa [pointSlice, pointSliceDerivative, Function.comp] using
      (hUpper.prodMk hLower.neg).comp
        (x, lam)
        (ContinuousLinearMap.fst ℝ (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)).hasFDerivAt
  have hCorrection :
      HasFDerivAt correction correctionDerivative (x, lam) := by
    -- The centered multiplier-action correction differentiates only in the multiplier direction
    -- at the base point because the centered factor vanishes there.
    simpa [correction, correctionDerivative, matrixToCLM, A, ContinuousLinearMap.comp_apply,
      sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      ((centeredConstraintActionUpper_hasFDerivAt_of_contDiffAt
          (problem := problem)
          (x := x)
          (lam := lam)
          hConstraintC2).neg).prodMk
        (hasFDerivAt_const
          (x := (x, lam))
          (c := (0 : LagrangeNewtonMultiplier m)))
  have hConstraintVectorC2 :
      ContDiffAt ℝ 2 problem.constraintVector x := by
    refine (contDiffAt_piLp' (p := (2 : ENNReal)) ?_)
    intro i
    simpa [EqualityConstrainedProblem.constraintVector] using hConstraintC2 i
  have hObjectiveLocal :
      ∃ s ∈ nhds x, ContDiffOn ℝ 2 problem.objective s :=
    hObjectiveC2.contDiffOn (m := 2) (le_rfl) (by
      intro hTop
      simp at hTop)
  have hConstraintLocal :
      ∃ s ∈ nhds x, ContDiffOn ℝ 2 problem.constraintVector s :=
    hConstraintVectorC2.contDiffOn (m := 2) (le_rfl) (by
      intro hTop
      simp at hTop)
  rcases hObjectiveLocal with ⟨sObjective, hsObjectiveNhd, hsObjectiveC2⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with
    ⟨rObjective, hrObjective, hballObjective⟩
  have hObjectiveBallC2 :
      ContDiffOn ℝ 2 problem.objective (Metric.ball x rObjective) :=
    hsObjectiveC2.mono hballObjective
  rcases hConstraintLocal with ⟨sConstraint, hsConstraintNhd, hsConstraintC2⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with
    ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hConstraintBallC2 :
      ContDiffOn ℝ 2 problem.constraintVector (Metric.ball x rConstraint) :=
    hsConstraintC2.mono hballConstraint
  have hEventuallyObjective :
      ∀ᶠ z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in nhds (x, lam),
        z.1 ∈ Metric.ball x rObjective := by
    exact
      (continuous_fst.continuousAt :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
          (x, lam)).tendsto (Metric.ball_mem_nhds x hrObjective)
  have hEventuallyConstraint :
      ∀ᶠ z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m in nhds (x, lam),
        z.1 ∈ Metric.ball x rConstraint := by
    exact
      (continuous_fst.continuousAt :
        ContinuousAt
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
          (x, lam)).tendsto (Metric.ball_mem_nhds x hrConstraint)
  have hEventuallyEq :
      (fun z ↦ pointSlice z + correction z) =ᶠ[nhds (x, lam)]
        signedLagrangeNewtonResidualState problem := by
    filter_upwards [hEventuallyObjective, hEventuallyConstraint] with z hzObjective hzConstraint
    have hObjectiveAt : ContDiffAt ℝ 2 problem.objective z.1 :=
      hObjectiveBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hzObjective)
    have hConstraintVectorAt : ContDiffAt ℝ 2 problem.constraintVector z.1 :=
      hConstraintBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hzConstraint)
    have hConstraintAt :
        ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) z.1 := by
      intro i
      have hApply :
          ContDiffAt ℝ 2 (fun v : LagrangeNewtonMultiplier m ↦ v i) (problem.constraintVector z.1) :=
        (contDiffAt_piLp 2).1 contDiffAt_id i
      change
        ContDiffAt ℝ 2
          (((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector))
          z.1
      simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
        hApply.comp z.1 hConstraintVectorAt
    -- Replace the model sum by the exact signed residual once the local `C²` hypotheses hold.
    -- Replace the model sum by the exact signed residual once the local `C²` hypotheses hold.
    simpa [pointSlice, correction] using
      (signedResidualState_eq_livePointSlice_add_correction_of_contDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn)
        (hConstraintContDiffOn := hConstraintContDiffOn)
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := z.1)
        (lam0 := lam)
        (lam := z.2)
        hObjectiveAt
        hConstraintAt)
  have hSigned :
      HasFDerivAt
        (signedLagrangeNewtonResidualState problem)
        (pointSliceDerivative + correctionDerivative)
        (x, lam) := by
    exact (hPointSlice.add hCorrection).congr_of_eventuallyEq hEventuallyEq.symm
  have hUpper :
      fderiv ℝ
          (fun y : LagrangeNewtonPoint n ↦
            gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y)
          x
          p =
        Matrix.toEuclideanLin
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
          p := by
    -- Rewrite the live Lagrangian-gradient derivative as the Hessian matrix action.
    have hFDerivEq :
        fderiv ℝ
            (fun y : LagrangeNewtonPoint n ↦
              gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lam) y)
            x =
          hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x :=
      (lagrangianGradient_hasFDerivAt_of_contDiffAt
        (problem := problem)
        (lambdaStar := lam)
        (x := x)
        hObjectiveC2
        hConstraintC2).fderiv
    simpa [hFDerivEq] using
      genericHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt
        (f := fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
        (x := x)
        (d := p)
  have hConstraint :
      fderiv ℝ problem.constraintVector x p =
        WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp) :=
    constraintVector_fderiv_apply_eq_constraintGradientTranspose_of_contDiffAt
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      (x := x)
      (hConstraintC2 := hConstraintC2)
      (p := p)
  -- Evaluate the packaged derivative on `(p, v)` and normalize the two blocks to the live KKT
  -- action.
  calc
    fderiv ℝ (signedLagrangeNewtonResidualState problem) (x, lam) (p, v)
        = (pointSliceDerivative + correctionDerivative) (p, v) := by
            rw [hSigned.fderiv]
    _ =
      ( Matrix.toEuclideanLin
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
          p -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) v
      , -(WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp)) ) := by
        have hFirst :
            ((pointSliceDerivative + correctionDerivative) (p, v)).1 =
              Matrix.toEuclideanLin
                (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
                p -
                Matrix.toEuclideanLin (problem.constraintGradientMatrix x) v := by
          -- Evaluate the upper block of the derivative sum before substituting the Hessian/KKT
          -- normal forms.
          simp [pointSliceDerivative, correctionDerivative, ContinuousLinearMap.comp_apply, A,
            matrixToCLM, hUpper, sub_eq_add_neg]
        have hSecond :
            ((pointSliceDerivative + correctionDerivative) (p, v)).2 =
              -(WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp)) := by
          -- The lower block is exactly the negated constraint-vector derivative at the live
          -- point.
          simp [pointSliceDerivative, correctionDerivative, ContinuousLinearMap.comp_apply,
            hConstraint]
        exact Prod.ext hFirst hSecond

/-- Helper for Chapter12 Lemma 12.1.5: a KKT-system witness on the live Hessian and Jacobian
rewrites directly to the product-space current-action owner used by the signed residual. -/
private lemma currentKktAction_eq_of_kktSystem
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {p rhs₁ : LagrangeNewtonPoint n}
    {v rhs₂ : LagrangeNewtonMultiplier m}
    (hSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
        (problem.constraintGradientMatrix x)
        rhs₁
        rhs₂
        p
        v) :
    ( Matrix.toEuclideanLin
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
        p -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) v
    , -(WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp)) ) =
      (rhs₁, rhs₂) := by
  -- Read the KKT block equations coordinatewise in the exact product owner used downstream.
  refine Prod.ext ?_ ?_
  · ext i
    simpa using congrArg (fun w : Fin n → ℝ ↦ w i) hSystem.primal_eq
  · ext i
    simpa using congrArg (fun w : Fin m → ℝ ↦ w i) hSystem.dual_eq

/-- Helper for Chapter12 Lemma 12.1.5: composing the live signed-residual derivative formula with
the KKT-system block solve yields the exact rhs pair without repeated transport. -/
private lemma signedResidualStateFDeriv_apply_eq_of_kktSystem
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {p rhs₁ : LagrangeNewtonPoint n}
    {v rhs₂ : LagrangeNewtonMultiplier m}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x)
    (hSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
        (problem.constraintGradientMatrix x)
        rhs₁
        rhs₂
        p
        v) :
    fderiv ℝ (signedLagrangeNewtonResidualState problem) (x, lam) (p, v) = (rhs₁, rhs₂) := by
  -- First normalize the derivative to the live KKT action, then collapse it with the solved
  -- block system.
  calc
    fderiv ℝ (signedLagrangeNewtonResidualState problem) (x, lam) (p, v)
        =
      ( Matrix.toEuclideanLin
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x)
          p -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) v
      , -(WithLp.toLp 2 ((problem.constraintGradientMatrix x).transpose.mulVec p.ofLp)) ) := by
          simpa using
            signedResidualStateFDeriv_apply_eq_currentKktAction_of_contDiffAt
              (method := method)
              (xStar := xStar)
              (lambdaStar := lambdaStar)
              (problem := problem)
              (hMethod := hMethod)
              (hObjectiveContDiffOn := hObjectiveContDiffOn)
              (hConstraintContDiffOn := hConstraintContDiffOn)
              (hSourceIterateTendsto := hSourceIterateTendsto)
              (hFullColumnRank := hFullColumnRank)
              (hSecondOrderSufficient := hSecondOrderSufficient)
              (x := x)
              (lam := lam)
              (hObjectiveC2 := hObjectiveC2)
              (hConstraintC2 := hConstraintC2)
              (p := p)
              (v := v)
    _ = (rhs₁, rhs₂) := currentKktAction_eq_of_kktSystem
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      hSystem

/-- Helper for Chapter12 Lemma 12.1.5: the signed residual state is a Chapter 3 regular zero at
`(xStar, lambdaStar)`. This packages the already-stabilized root value and derivative
invertibility together with a genuine neighborhood `C¹` witness, so later arguments can reuse
the standard regular-zero APIs instead of reopening the derivative block. -/
private lemma signedResidualState_isRegularZero :
    IsRegularZero (signedLagrangeNewtonResidualState problem) (xStar, lambdaStar) := by
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  let r : ℝ := min rObjective rConstraint
  let sX : Set (LagrangeNewtonPoint n) := Metric.ball xStar r
  let sProd : Set (LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :=
    Metric.ball (xStar, lambdaStar) r
  have hr_pos : 0 < r := by
    dsimp [r]
    exact lt_min hrObjective hrConstraint
  have hsX_open : IsOpen sX := Metric.isOpen_ball
  have hsObjectiveBallC3 :
      ContDiffOn ℝ 3 problem.objective sX :=
    hsObjectiveC3.mono <| by
      intro x hx
      exact hballObjective (Metric.ball_subset_ball (min_le_left _ _) hx)
  have hsConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector sX :=
    hsConstraintC3.mono <| by
      intro x hx
      exact hballConstraint (Metric.ball_subset_ball (min_le_right _ _) hx)
  have hsProdNhd : sProd ∈ nhds (xStar, lambdaStar) :=
    Metric.ball_mem_nhds _ hr_pos
  have hMapsToFst : Set.MapsTo Prod.fst sProd sX := by
    intro z hz
    have hzNorm :
        ‖z - (xStar, lambdaStar)‖ < r := by
      simpa [sProd, Metric.mem_ball, dist_eq_norm] using hz
    have hFstNorm :
        ‖z.1 - xStar‖ ≤ ‖z - (xStar, lambdaStar)‖ := by
      simpa [Prod.norm_def] using
        (le_max_left ‖z.1 - xStar‖ ‖z.2 - lambdaStar‖ :
          ‖z.1 - xStar‖ ≤ max ‖z.1 - xStar‖ ‖z.2 - lambdaStar‖)
    exact by
      simpa [sX, Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hFstNorm hzNorm
  have hObjectiveGradientOn :
      ContDiffOn ℝ 1 (gradient problem.objective) sX :=
    gradient_contDiffOn_of_contDiffOn
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hsX_open hsObjectiveBallC3
  have hConstraintGradientOn :
      ∀ i : Fin m, ContDiffOn ℝ 1 (gradient (problem.constraint i)) sX := by
    intro i
    have hConstraintCoordC3 :
        ContDiffOn ℝ 3 (problem.constraint i) sX := by
      -- Project the vector-valued `C³` neighborhood witness to the `i`-th scalar constraint.
      change
        ContDiffOn ℝ 3
          (((fun v : LagrangeNewtonMultiplier m ↦ v i) ∘ problem.constraintVector))
          sX
      simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
        (contDiff_piLp_apply (p := (2 : ENNReal)) (i := i)).comp_contDiffOn hsConstraintBallC3
    exact
      gradient_contDiffOn_of_contDiffOn
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
        hsX_open hConstraintCoordC3
  have hUpperActionOn :
      ContDiffOn ℝ 1
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          ∑ i : Fin m, z.2 i • gradient (problem.constraint i) z.1)
        sProd := by
    -- Rewrite the Jacobian action as the multiplier-weighted gradient sum and prove it termwise.
    refine ContDiffOn.sum ?_
    intro i _
    have hCoeff :
        ContDiffOn ℝ 1 (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.2 i) sProd :=
      ((contDiff_piLp_apply (p := (2 : ENNReal)) (i := i)).comp contDiff_snd).contDiffOn
    have hGrad :
        ContDiffOn ℝ 1
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            gradient (problem.constraint i) z.1)
          sProd :=
      (hConstraintGradientOn i).comp contDiff_fst.contDiffOn hMapsToFst
    exact hCoeff.smul hGrad
  have hUpperResidualOn :
      ContDiffOn ℝ 1
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          gradient problem.objective z.1 -
            ∑ i : Fin m, z.2 i • gradient (problem.constraint i) z.1)
        sProd := by
    -- The upper signed-residual block is the objective gradient minus the constraint-gradient
    -- action.
    exact
      ((hObjectiveGradientOn.comp contDiff_fst.contDiffOn hMapsToFst)).sub hUpperActionOn
  have hLowerResidualOn :
      ContDiffOn ℝ 1
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          -problem.constraintVector z.1)
        sProd := by
    -- The lower signed-residual block is just the negated constraint vector on the primal slice.
    exact
      ((hsConstraintBallC3.of_le (by norm_num)).comp contDiff_fst.contDiffOn hMapsToFst).neg
  have hModelOn :
      ContDiffOn ℝ 1
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          ( gradient problem.objective z.1 -
              ∑ i : Fin m, z.2 i • gradient (problem.constraint i) z.1
          , -problem.constraintVector z.1 ))
        sProd :=
    hUpperResidualOn.prodMk hLowerResidualOn
  have hContDiffOn :
      ContDiffOn ℝ 1 (signedLagrangeNewtonResidualState problem) sProd := by
    -- Normalize the signed residual once to the explicit objective-gradient and
    -- constraint-gradient-combination model.
    refine hModelOn.congr ?_
    intro z hz
    have hActionEq :
        Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) z.2 =
          ∑ i : Fin m, z.2 i • gradient (problem.constraint i) z.1 := by
      rw [constraintGradientMatrix_mul_eq_constraintGradientCombination
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient]
      simp [EqualityConstrainedProblem.constraintGradientCombination_eq]
    ext <;> simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq, hActionEq]
  have hRootDerivative :
      HasFDerivAt
        (signedLagrangeNewtonResidualState problem)
        (signedResidualStateRootDerivative xStar lambdaStar problem)
        (xStar, lambdaStar) :=
    signedResidualState_hasFDerivAt_root
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  refine ⟨?_, ⟨sProd, hsProdNhd, hContDiffOn⟩, ?_⟩
  · exact
      signedLagrangeNewtonResidualState_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  · -- The packaged root derivative is exactly the Fréchet derivative at the root and is already
    -- known to be invertible from the frozen root-KKT argument.
    simpa [hRootDerivative.fderiv] using
      signedResidualStateRootDerivative_isInvertible
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient

/-- Helper for Chapter12 Lemma 12.1.5: any sequence converging to the regular zero of the
signed residual eventually satisfies a linear upper norm comparison against its distance to the
root. This packages the Chapter 3.6 local comparison theorem in the exact owner used later. -/
private lemma signedResidualState_isBigO_error_of_tendsto
    {z : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m}
    (hz : Tendsto z atTop (nhds (xStar, lambdaStar))) :
    (fun k ↦ ‖signedLagrangeNewtonResidualState problem (z k)‖) =O[atTop]
      (fun k ↦ ‖z k - (xStar, lambdaStar)‖) := by
  let A := fderiv ℝ (signedLagrangeNewtonResidualState problem) (xStar, lambdaStar)
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  rcases
      (show
          ∃ δ > 0,
            ∀ ⦃y : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m⦄,
              ‖y - (xStar, lambdaStar)‖ < δ →
                (1 / α) * ‖y - (xStar, lambdaStar)‖ ≤
                    ‖signedLagrangeNewtonResidualState problem y‖ ∧
                  ‖signedLagrangeNewtonResidualState problem y‖ ≤
                    α * ‖y - (xStar, lambdaStar)‖ by
        simpa [A, β, α] using
          norm_image_bounds_near_root_of_invertible_fderiv
            (signedLagrangeNewtonResidualState problem)
            (xStar, lambdaStar)
            (signedResidualState_isRegularZero
              method xStar lambdaStar problem hMethod hObjectiveContDiffOn
              hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
              hSecondOrderSufficient)) with
    ⟨δ, hδ_pos, hδbound⟩
  have hzBall :
      ∀ᶠ k in atTop, z k ∈ Metric.ball (xStar, lambdaStar) δ := by
    -- Convergence to the root eventually places the sequence inside the Chapter 3.6 comparison
    -- ball.
    exact hz.eventually (Metric.ball_mem_nhds (xStar, lambdaStar) hδ_pos)
  refine Asymptotics.IsBigO.of_bound α ?_
  filter_upwards [hzBall] with k hk
  have hkNorm :
      ‖z k - (xStar, lambdaStar)‖ < δ := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg, norm_sub_rev] using hk
  -- Inside the comparison ball, keep only the upper estimate needed for the later source route.
  have hkBound :=
    (hδbound (y := z k) hkNorm).2
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
    hkBound

/-- Helper for Chapter12 Lemma 12.1.5: along the frozen-`lambdaStar` tail, the signed residual
is `O(‖x_k - xStar‖)`. This is the root-centered control used when the source proof freezes the
multiplier before estimating the remaining nonlinear terms. -/
private lemma eventually_signedResidualState_normalForm_at_iterate
    (hObjectiveContDiffOnLocal :
      ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
    (hConstraintContDiffOnLocal :
      ∃ s : Set (LagrangeNewtonPoint n),
        s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    ∀ᶠ k in atTop,
      signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) =
        ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
            (method.iterate k)
        , -problem.constraintVector (method.iterate k) ) +
          ( -Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              (method.multiplier k - lambdaStar)
          , (0 : LagrangeNewtonMultiplier m) ) := by
  rcases hObjectiveContDiffOnLocal with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOnLocal with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hBallObjectiveC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hBallConstraintC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hEventuallyObjective :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rObjective :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrObjective)
  have hEventuallyConstraint :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rConstraint :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrConstraint)
  filter_upwards [hEventuallyObjective, hEventuallyConstraint] with k hkObjective hkConstraint
  have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective (method.iterate k) := by
    exact
      (hBallObjectiveC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkObjective)).of_le
        (by norm_num)
  have hConstraintVectorC3 :
      ContDiffAt ℝ 3 problem.constraintVector (method.iterate k) :=
    hBallConstraintC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkConstraint)
  have hConstraintC2 :
      ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) (method.iterate k) := by
    intro i
    have hConstraintC3 :
        ContDiffAt ℝ 3 (problem.constraint i) (method.iterate k) := by
      -- Project the vector-valued `C³` regularity to the `i`-th scalar constraint.
      change
        ContDiffAt ℝ 3
          ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector)
          (method.iterate k)
      have hApply :
          ContDiffAt ℝ 3
            (fun v : LagrangeNewtonMultiplier m ↦ v i)
            (problem.constraintVector (method.iterate k)) :=
        (contDiffAt_piLp 2).1 contDiffAt_id i
      simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
        hApply.comp (method.iterate k) hConstraintVectorC3
    exact hConstraintC3.of_le (by norm_num)
  -- Apply the pointwise normal form after entering the local `C³` neighborhoods.
  have hGradientEq :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
          (method.iterate k) =
        gradient problem.objective (method.iterate k) -
          Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            lambdaStar :=
    gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
      (problem := problem)
      (x := method.iterate k)
      (lam := lambdaStar)
      hObjectiveC2 hConstraintC2
  ext
  · rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq]
    rw [hGradientEq]
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  · simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq]

/-- Helper for Chapter12 Lemma 12.1.5: on an active stage, applying the current-stage KKT matrix
to the full-step trial-pair error separates into the active signed-residual solve and the current
primal-error correction. This is the exact source-style transport before estimating the rhs by the
mixed-order textbook bound. -/
private lemma activeStage_trialPairErrorEquationAtLambdaStar
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    let x := method.iterate k
    let lam := method.multiplier k
    let δx := method.pointDirection k
    let δlam := method.multiplierDirection k
    let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
    let A := problem.constraintGradientMatrix x
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        k).mulVec
      (Sum.elim
        (x + δx - xStar)
        (lam + δlam - lambdaStar)) =
      Sum.elim
        (Matrix.toEuclideanLin W (x - xStar) -
          (lagrangeNewtonRootResidual problem x lambdaStar).1)
        ((lagrangeNewtonRootResidual problem x 0).2 -
          WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp)) := by
  let x := method.iterate k
  let lam := method.multiplier k
  let δx := method.pointDirection k
  let δlam := method.multiplierDirection k
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let A := problem.constraintGradientMatrix x
  have hShiftedSolve :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim δx (lam + δlam - lambdaStar)) =
          Sum.elim
            (-(lagrangeNewtonRootResidual problem x lambdaStar).1)
            (lagrangeNewtonRootResidual problem x 0).2 := by
    -- Reuse the already normalized active-stage KKT solve centered at `lambdaStar`.
    simpa [x, lam, δx, δlam, W, A] using
      activeStage_shiftedDirectionEquation_asKktSolveAtLambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk hNotTerminated
  have hCurrentPrimalError :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim (x - xStar) (0 : LagrangeNewtonMultiplier m)) =
          Sum.elim
            (Matrix.toEuclideanLin W (x - xStar))
            (-(WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp))) := by
    -- Evaluate the same KKT matrix on the pure primal-error correction.
    have hSystem :
        SatisfiesEqualityConstrainedQpKKTSystem
          W
          A
          (Matrix.toEuclideanLin W (x - xStar))
          (-(WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp)))
          (x - xStar)
          (0 : LagrangeNewtonMultiplier m) := by
      constructor
      · -- The upper block is the Hessian action because the multiplier component is zero.
        ext i
        simpa [Matrix.mulVec_sub, W, A]
      · -- The lower block is the negative Jacobian transpose acting on the primal error.
        ext i
        simp [A]
    simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
      EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
      (kktMatrix_mulVec_sumElim_iff
        W
        A
        (Matrix.toEuclideanLin W (x - xStar))
        (-(WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp)))
        (x - xStar)
        (0 : LagrangeNewtonMultiplier m)).2 hSystem
  have hTrialPairDecomp :
      Sum.elim
          (x + δx - xStar).ofLp
          (lam + δlam - lambdaStar).ofLp =
        Sum.elim δx.ofLp (lam + δlam - lambdaStar).ofLp +
          Sum.elim (x - xStar).ofLp ((0 : LagrangeNewtonMultiplier m).ofLp) := by
    -- Split the trial-pair error into the shifted Step-2 solve plus the current primal error.
    ext i <;> cases i <;>
      simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hShiftedSolve' :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim δx.ofLp ((lam + δlam - lambdaStar).ofLp)) =
          Sum.elim
            (-(lagrangeNewtonRootResidual problem x lambdaStar).1).ofLp
            (lagrangeNewtonRootResidual problem x 0).2.ofLp := by
    simpa using hShiftedSolve
  have hCurrentPrimalError' :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim (x - xStar).ofLp ((0 : LagrangeNewtonMultiplier m).ofLp)) =
          Sum.elim
            ((Matrix.toEuclideanLin W (x - xStar)).ofLp)
            (-(WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp))).ofLp := by
    simpa using hCurrentPrimalError
  calc
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        k).mulVec
      (Sum.elim
        (x + δx - xStar)
        (lam + δlam - lambdaStar))
        =
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim
          (x + δx - xStar).ofLp
          (lam + δlam - lambdaStar).ofLp) := by
            rfl
  _ =
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim δx.ofLp (lam + δlam - lambdaStar).ofLp +
          Sum.elim (x - xStar).ofLp ((0 : LagrangeNewtonMultiplier m).ofLp)) := by
            rw [hTrialPairDecomp]
  _ =
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          k).mulVec
        (Sum.elim δx.ofLp (lam + δlam - lambdaStar).ofLp) +
        (method.kktMatrixAt problem
            (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
            k).mulVec
          (Sum.elim (x - xStar).ofLp ((0 : LagrangeNewtonMultiplier m).ofLp)) := by
            rw [Matrix.mulVec_add]
  _ =
      Sum.elim
        (-(lagrangeNewtonRootResidual problem x lambdaStar).1)
        (lagrangeNewtonRootResidual problem x 0).2 +
      Sum.elim
        (Matrix.toEuclideanLin W (x - xStar))
        (-(WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp))) := by
          rw [hShiftedSolve', hCurrentPrimalError']
  _ =
      Sum.elim
        (Matrix.toEuclideanLin W (x - xStar) -
          (lagrangeNewtonRootResidual problem x lambdaStar).1)
        ((lagrangeNewtonRootResidual problem x 0).2 -
          WithLp.toLp 2 (A.transpose.mulVec (x - xStar).ofLp)) := by
            ext i <;> cases i <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Helper for Chapter12 Lemma 12.1.5: at any point where the objective and constraints are
`C²`, the upper frozen current-base block is exactly the current-point Taylor remainder of the
frozen-`lambdaStar` Lagrangian gradient. -/
private lemma frozenCurrentBaseUpperFormula_of_contDiffAt
    {x : LagrangeNewtonPoint n}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    Matrix.toEuclideanLin
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        (x - xStar) -
      (lagrangeNewtonRootResidual problem x lambdaStar).1 =
    gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar -
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x -
      hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
        (xStar - x) := by
  have hGradientEq :
      (lagrangeNewtonRootResidual problem x lambdaStar).1 =
        gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x := by
    -- Normalize the upper residual block to the frozen-multiplier Lagrangian gradient.
    have hEq :=
      gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
        (problem := problem)
        (x := x)
        (lam := lambdaStar)
        hObjectiveC2
        hConstraintC2
    simpa [lagrangeNewtonRootResidual_eq] using hEq.symm
  have hSub : x - xStar = -(xStar - x) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hRoot :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar = 0 := by
    have hKKT :=
      kktPoint_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
    -- The KKT root at `xStar` is exactly stationarity of the frozen-`lambdaStar` Lagrangian.
    simpa using hKKT.stationarity
  calc
    Matrix.toEuclideanLin
          (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
          (x - xStar) -
        (lagrangeNewtonRootResidual problem x lambdaStar).1
        =
      hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
          (x - xStar) -
        gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x := by
          rw [genericHessianAt_apply_eq_toEuclideanLin_hessianMatrixAt, hGradientEq]
    _ =
      hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
          (-(xStar - x)) -
        gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x := by
          rw [hSub]
    _ =
      -(hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
          (xStar - x)) -
        gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x := by
          simp
    _ =
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) xStar -
        gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x -
        hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
          (xStar - x) := by
          simp [hRoot, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Helper for Chapter12 Lemma 12.1.5: along the actual iterate tail, the frozen-`lambdaStar`
Lagrangian-gradient Taylor remainder is quadratically small in the primal error. -/
private lemma frozenLagrangianTaylorRemainder_isBigO_sq
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦
      ‖gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar) xStar -
        gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar)
          (method.iterate k) -
        hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
          (method.iterate k) (xStar - method.iterate k)‖) =O[atTop]
      (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) := by
  let F : LagrangeNewtonPoint n → LagrangeNewtonPoint n :=
    fun y ↦ gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar) y
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  let r : ℝ := min rObjective rConstraint
  have hr_pos : 0 < r := by
    dsimp [r]
    positivity
  have hObjectiveBallC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar r) := by
    refine hsObjectiveC3.mono ?_
    intro x hx
    exact hballObjective <| by
      rw [Metric.mem_ball] at hx ⊢
      exact lt_of_lt_of_le hx (min_le_left _ _)
  have hConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar r) := by
    refine hsConstraintC3.mono ?_
    intro x hx
    exact hballConstraint <| by
      rw [Metric.mem_ball] at hx ⊢
      exact lt_of_lt_of_le hx (min_le_right _ _)
  have hLagrangianBallC3 :
      ContDiffOn ℝ 3
        (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
        (Metric.ball xStar r) := by
    have hConstraintSumC3 :
        ContDiffOn ℝ 3
          (fun y : LagrangeNewtonPoint n ↦
            ∑ i : Fin m, lambdaStar i * problem.constraint i y)
          (Metric.ball xStar r) := by
      refine ContDiffOn.sum ?_
      intro i _
      have hCoordC3 :
          ContDiffOn ℝ 3 (problem.constraint i) (Metric.ball xStar r) := by
        change
          ContDiffOn ℝ 3
            (((fun v : LagrangeNewtonMultiplier m ↦ v i) ∘ problem.constraintVector))
            (Metric.ball xStar r)
        simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
          ((contDiff_piLp_apply (p := (2 : ENNReal)) (i := i)).comp_contDiffOn hConstraintBallC3)
      exact contDiffOn_const.mul hCoordC3
    -- Package the fixed-multiplier Lagrangian as objective minus the weighted constraint sum.
    simpa [EqualityConstrainedProblem.lagrangian_eq] using
      hObjectiveBallC3.sub hConstraintSumC3
  have hFContDiffOnBall :
      ContDiffOn ℝ 2 F (Metric.ball xStar r) := by
    -- Differentiate the frozen-multiplier Lagrangian once on the local `C³` ball.
    exact
      gradient_contDiffOn_two_of_contDiffOn
        (f := fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
        Metric.isOpen_ball hLagrangianBallC3
  have hRadiusHalfLt : r / 2 < r := by
    nlinarith
  have hRadiusQuarterLt : (r / 2) / 2 < r := by
    nlinarith
  have hObjectiveC2At :
      ∀ {x : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          ContDiffAt ℝ 2 problem.objective x := by
    intro x hx
    have hxBall : x ∈ Metric.ball xStar r :=
      Metric.closedBall_subset_ball hRadiusQuarterLt hx
    exact
      (hObjectiveBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hxBall)).of_le (by norm_num)
  have hConstraintC2At :
      ∀ {x : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
    intro x hx i
    have hxBall : x ∈ Metric.ball xStar r :=
      Metric.closedBall_subset_ball hRadiusQuarterLt hx
    exact
      (constraintContDiffAt_of_constraintVectorContDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hVectorContDiffAt := hConstraintBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hxBall))
        i).of_le (by norm_num)
  have hFContDiffOnClosed :
      ContDiffOn ℝ 2 F (Metric.closedBall xStar (r / 2)) := by
    refine hFContDiffOnBall.mono ?_
    intro x hx
    exact Metric.closedBall_subset_ball hRadiusHalfLt hx
  have hDerivAt :
      ∀ ⦃x : LagrangeNewtonPoint n⦄,
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          HasFDerivAt
            F
            (hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
            x := by
    intro x hx
    -- On the inner closed ball, the frozen-multiplier Lagrangian gradient has the expected
    -- Hessian derivative in the explicit owner spelling `F`.
    simpa [F] using
      frozenLagrangianGradient_hasFDerivAt_of_contDiffAt
        (problem := problem)
        (lambdaStar := lambdaStar)
        (x := x)
        (hObjectiveC2At hx)
        (hConstraintC2At hx)
  have hRoot :
      F xStar = 0 := by
    have hKKT :=
      kktPoint_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
    -- The root stationarity equation is exactly the frozen-multiplier Lagrangian gradient.
    simpa [F] using hKKT.stationarity
  rcases
      linearizationError_le_mul_sq_on_closedBall
        (F := F)
        (A := fun x ↦
          hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        (xCenter := xStar)
        (ρ := r / 2)
        (by positivity)
        hFContDiffOnClosed
        hDerivAt with
    ⟨C, hC_pos, hTaylor⟩
  have hIterateClosed :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.closedBall xStar ((r / 2) / 2) := by
    have hIterateBall :
        ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar ((r / 2) / 2) :=
      hIterateTendsto.eventually (Metric.ball_mem_nhds xStar (by positivity))
    filter_upwards [hIterateBall] with k hk
    exact Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hk))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hIterateClosed] with k hk
  let x := method.iterate k
  have hTaylorBound :
      ‖F xStar - F x -
          hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
            (xStar - x)‖ ≤
        C * ‖x - xStar‖ ^ (2 : ℕ) := by
    have hBound :=
      hTaylor hk
        (Metric.mem_closedBall_self (show 0 ≤ (r / 2) / 2 by positivity))
    simpa [x, norm_sub_rev] using hBound
  simpa [F, x] using hTaylorBound

/-- Helper for Chapter12 Lemma 12.1.5: along the actual iterate tail, the upper frozen
current-base block agrees with the norm of the frozen-`lambdaStar` Lagrangian Taylor remainder. -/
private lemma frozenCurrentBaseUpperBlock_eventuallyEq_taylorRemainder
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖) =ᶠ[atTop]
      (fun k ↦
        ‖gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar) xStar -
          gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar)
            (method.iterate k) -
          hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
            (method.iterate k) (xStar - method.iterate k)‖) := by
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  let r : ℝ := min rObjective rConstraint
  have hObjectiveBallC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar r) := by
    refine hsObjectiveC3.mono ?_
    intro x hx
    exact hballObjective <| by
      rw [Metric.mem_ball] at hx ⊢
      exact lt_of_lt_of_le hx (min_le_left _ _)
  have hConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar r) := by
    refine hsConstraintC3.mono ?_
    intro x hx
    exact hballConstraint <| by
      rw [Metric.mem_ball] at hx ⊢
      exact lt_of_lt_of_le hx (min_le_right _ _)
  have hRadiusQuarterLt : (r / 2) / 2 < r := by
    have hr_pos : 0 < r := by
      dsimp [r]
      positivity
    nlinarith
  have hObjectiveC2At :
      ∀ {x : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          ContDiffAt ℝ 2 problem.objective x := by
    intro x hx
    have hxBall : x ∈ Metric.ball xStar r :=
      Metric.closedBall_subset_ball hRadiusQuarterLt hx
    exact
      (hObjectiveBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hxBall)).of_le (by norm_num)
  have hConstraintC2At :
      ∀ {x : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
    intro x hx i
    have hxBall : x ∈ Metric.ball xStar r :=
      Metric.closedBall_subset_ball hRadiusQuarterLt hx
    exact
      (constraintContDiffAt_of_constraintVectorContDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hVectorContDiffAt := hConstraintBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hxBall))
        i).of_le (by norm_num)
  have hIterateClosed :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.closedBall xStar ((r / 2) / 2) := by
    have hIterateBall :
        ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar ((r / 2) / 2) :=
      hIterateTendsto.eventually (Metric.ball_mem_nhds xStar (by positivity))
    filter_upwards [hIterateBall] with k hk
    exact Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hk))
  filter_upwards [hIterateClosed] with k hk
  let x := method.iterate k
  have hCurrentVec :
      (currentBaseFrozenPointSlice method xStar lambdaStar problem k).1 =
        gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar) xStar -
          gradient (fun z : LagrangeNewtonPoint n ↦ problem.lagrangian z lambdaStar) x -
          hessianAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
            (xStar - x) := by
    -- Read the upper frozen current-base block through the named Taylor-remainder interface.
    simpa [currentBaseFrozenPointSlice, x] using!
      frozenCurrentBaseUpperFormula_of_contDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hObjectiveC2At hk)
        (hConstraintC2At hk)
  simpa [x, hCurrentVec]

private lemma frozenCurrentBaseUpperBlock_isBigO_sq
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖) =O[atTop]
      (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) := by
  have hTaylor :=
    frozenLagrangianTaylorRemainder_isBigO_sq
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      hIterateTendsto
  have hEq :=
    frozenCurrentBaseUpperBlock_eventuallyEq_taylorRemainder
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      hIterateTendsto
  exact hTaylor.congr' hEq.symm Filter.EventuallyEq.rfl

/-- Helper for Chapter12 Lemma 12.1.5: the lower block of the frozen current-base rhs slice is
the current-point Taylor remainder of `constraintVector`, up to a harmless global sign, so it is
quadratically small along the actual iterate tail. -/
private lemma frozenCurrentBaseLowerBlock_isBigO_sq
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖) =O[atTop]
      (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) := by
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  let r : ℝ := rConstraint
  have hr_pos : 0 < r := hrConstraint
  have hConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar r) := by
    refine hsConstraintC3.mono ?_
    intro x hx
    exact hballConstraint hx
  have hRadiusHalfLt : r / 2 < r := by
    nlinarith
  have hRadiusQuarterLt : (r / 2) / 2 < r := by
    nlinarith
  have hConstraintC2At :
      ∀ {x : LagrangeNewtonPoint n},
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
    intro x hx i
    have hxBall : x ∈ Metric.ball xStar r :=
      Metric.closedBall_subset_ball hRadiusQuarterLt hx
    exact
      (constraintContDiffAt_of_constraintVectorContDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hVectorContDiffAt := hConstraintBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hxBall))
        i).of_le (by norm_num)
  have hFContDiffOnClosed :
      ContDiffOn ℝ 2 problem.constraintVector (Metric.closedBall xStar (r / 2)) := by
    refine (hConstraintBallC3.of_le (by norm_num)).mono ?_
    intro x hx
    exact Metric.closedBall_subset_ball hRadiusHalfLt hx
  have hDerivAt :
      ∀ ⦃x : LagrangeNewtonPoint n⦄,
        x ∈ Metric.closedBall xStar ((r / 2) / 2) →
          HasFDerivAt problem.constraintVector (fderiv ℝ problem.constraintVector x) x := by
    intro x hx
    -- On the inner closed ball, the constraint vector has the expected packaged Jacobian
    -- derivative.
    have hBase :=
      constraintVector_hasFDerivAt_of_contDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hConstraintC2 := hConstraintC2At hx)
    simpa [hBase.fderiv] using hBase
  have hRoot :
      problem.constraintVector xStar = 0 := by
    have hKKT :=
      kktPoint_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
    -- Feasibility at the root kills the equality-constraint block.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
  rcases
      linearizationError_le_mul_sq_on_closedBall
        (F := problem.constraintVector)
        (A := fun x ↦ fderiv ℝ problem.constraintVector x)
        (xCenter := xStar)
        (ρ := r / 2)
        (by positivity)
        hFContDiffOnClosed
        hDerivAt with
    ⟨C, hC_pos, hTaylor⟩
  have hIterateClosed :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.closedBall xStar ((r / 2) / 2) := by
    have hIterateBall :
        ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar ((r / 2) / 2) :=
      hIterateTendsto.eventually (Metric.ball_mem_nhds xStar (by positivity))
    filter_upwards [hIterateBall] with k hk
    exact Metric.mem_closedBall.2 (le_of_lt (Metric.mem_ball.1 hk))
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hIterateClosed] with k hk
  let x := method.iterate k
  have hDerivativeEq :
      fderiv ℝ problem.constraintVector x (x - xStar) =
        WithLp.toLp 2
          (((problem.constraintGradientMatrix x).transpose).mulVec (x - xStar).ofLp) := by
    -- Rewrite the lower block once through the packaged derivative of `constraintVector`.
    simpa [x] using
      constraintVector_fderiv_apply_eq_constraintGradientTranspose_of_contDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hConstraintC2 := hConstraintC2At hk)
        (p := x - xStar)
  have hSub : x - xStar = -(xStar - x) := by
    simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hMapSub :
      fderiv ℝ problem.constraintVector x (x - xStar) =
        -(fderiv ℝ problem.constraintVector x (xStar - x)) := by
    rw [hSub]
    simp
  have hRewrite :
      problem.constraintVector x - fderiv ℝ problem.constraintVector x (x - xStar) =
        problem.constraintVector x + fderiv ℝ problem.constraintVector x (xStar - x) := by
    simpa [sub_eq_add_neg] using
      congrArg
        (fun v : LagrangeNewtonMultiplier m ↦ problem.constraintVector x - v)
        hMapSub
  have hCurrentVec :
      (currentBaseFrozenPointSlice method xStar lambdaStar problem k).2 =
        -(problem.constraintVector xStar - problem.constraintVector x -
          fderiv ℝ problem.constraintVector x (xStar - x)) := by
    -- Rewrite the current frozen lower block as the negative of the Taylor remainder for the
    -- constraint vector so the norm is unchanged.
    calc
      (currentBaseFrozenPointSlice method xStar lambdaStar problem k).2
          =
        problem.constraintVector x -
          fderiv ℝ problem.constraintVector x (x - xStar) := by
            simp [currentBaseFrozenPointSlice, x, hDerivativeEq]
      _ =
        problem.constraintVector x +
          fderiv ℝ problem.constraintVector x (xStar - x) := hRewrite
      _ =
        -(problem.constraintVector xStar - problem.constraintVector x -
          fderiv ℝ problem.constraintVector x (xStar - x)) := by
            simp [hRoot, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  have hTaylorBound :
      ‖problem.constraintVector xStar - problem.constraintVector x -
          fderiv ℝ problem.constraintVector x (xStar - x)‖ ≤
        C * ‖x - xStar‖ ^ (2 : ℕ) := by
    have hBound :=
      hTaylor hk
        (Metric.mem_closedBall_self (show 0 ≤ (r / 2) / 2 by positivity))
    simpa [x, norm_sub_rev] using hBound
  have hCurrentBound :
      ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖ ≤
        C * ‖method.iterate k - xStar‖ ^ (2 : ℕ) := by
    have hCurrentNorm :
        ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖ =
          ‖problem.constraintVector xStar - problem.constraintVector x -
              fderiv ℝ problem.constraintVector x (xStar - x)‖ := by
      rw [hCurrentVec, norm_neg]
    calc
      ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖
          =
        ‖problem.constraintVector xStar - problem.constraintVector x -
            fderiv ℝ problem.constraintVector x (xStar - x)‖ := hCurrentNorm
      _ ≤ C * ‖x - xStar‖ ^ (2 : ℕ) := hTaylorBound
      _ = C * ‖method.iterate k - xStar‖ ^ (2 : ℕ) := by simp [x]
  have hRightNonneg : 0 ≤ C * ‖method.iterate k - xStar‖ ^ (2 : ℕ) := by
    positivity
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hRightNonneg] using
    hCurrentBound

private lemma currentBaseFrozenPointSlice_isBigO_sq
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) := by
  have hUpper :
      (fun k ↦ ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖) =O[atTop]
        (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) :=
    frozenCurrentBaseUpperBlock_isBigO_sq
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hLower :
      (fun k ↦ ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖) =O[atTop]
        (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) :=
    frozenCurrentBaseLowerBlock_isBigO_sq
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hPairNormLe :
      (fun k ↦ ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖)
        =O[atTop]
        (fun k ↦
          ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖ +
            ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖) := by
    refine Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ ?_
    have hk :=
      currentBaseFrozenPointSlice_norm_le_upper_lower
        method xStar lambdaStar problem k
    have hkRightNonneg :
        0 ≤
          ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖ +
            ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖ := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hkRightNonneg] using hk
  have hUpperLower :
      (fun k ↦
        ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).1‖ +
          ‖(currentBaseFrozenPointSlice method xStar lambdaStar problem k).2‖) =O[atTop]
        (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) :=
    hUpper.add hLower
  -- Keep the downstream owner frozen and package the two scalar quadratic bounds only at the
  -- final `WithLp`-pair layer.
  exact hPairNormLe.trans hUpperLower

/-- Helper for Chapter12 Lemma 12.1.5: the frozen current-base point-slice estimate is already
small enough for the mixed-order source denominator, because that denominator dominates the pure
quadratic primal error term pointwise. -/
private lemma currentBaseFrozenPointSlice_isBigO_mixedOrderSource
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  have hFrozenSq :
      (fun k ↦ ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖) =O[atTop]
        (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) :=
    currentBaseFrozenPointSlice_isBigO_sq
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hSqToMixed :
      (fun k ↦ ‖method.iterate k - xStar‖ ^ (2 : ℕ)) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖)) := by
    refine Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ ?_
    have hkBound :
        ‖method.iterate k - xStar‖ ^ (2 : ℕ) ≤
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖) := by
      calc
        ‖method.iterate k - xStar‖ ^ (2 : ℕ) =
          ‖method.iterate k - xStar‖ * ‖method.iterate k - xStar‖ := by
            rw [pow_two]
        _ ≤
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) := by
              nlinarith [norm_nonneg (method.iterate k - xStar),
                norm_nonneg (method.multiplier k - lambdaStar)]
    have hkRightNonneg :
        0 ≤ ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) := by
      positivity
    have hkFactorNonneg :
        0 ≤ ‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖ := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _),
      abs_of_nonneg hkRightNonneg, abs_of_nonneg hkFactorNonneg] using hkBound
  -- Route correction: consume the frozen point-slice bound through the exact mixed-order owner
  -- instead of reopening the monolithic quadratic packaging inside the main theorem.
  exact hFrozenSq.trans hSqToMixed

-- The next helper block isolates the pure linear-algebra closing step for the trial-pair
-- estimate, so later re-plans only need to supply the rhs asymptotic bound and the owner-level
-- inverse premise.
omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: a uniform coordinate bound on `ℝ^q` upgrades to a global
Euclidean norm bound. This is the stable way to convert KKT stack coordinate estimates back to
the primal and multiplier norms. -/
private lemma euclideanNorm_le_card_mul_of_coord_le
    {q : ℕ} {x : EuclideanSpace ℝ (Fin q)} {C : ℝ}
    (hC : 0 ≤ C)
    (hcoord : ∀ i : Fin q, ‖x i‖ ≤ C) :
    ‖x‖ ≤ (q : ℝ) * C := by
  -- Replace the Euclidean norm by the transported `ℓ₁` norm and bound each coordinate by `C`.
  calc
    ‖x‖ ≤ ‖x‖₁ := EuclideanSpace.norm_le_l1Norm x
    _ = ∑ i, |x i| := by rw [← EuclideanSpace.l1Norm_eq, EuclideanSpace.l1Norm_eq_sum_abs]
    _ ≤ ∑ _ : Fin q, C := by
      refine Finset.sum_le_sum ?_
      intro i hi
      simpa [Real.norm_eq_abs] using hcoord i
    _ = (q : ℝ) * C := by simp

omit method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient in
/-- Helper for Chapter12 Lemma 12.1.5: if each coordinate of `v` is bounded by `C`, then every
coordinate of `A.mulVec v` is bounded by the dimension times the entrywise matrix norm of `A`
times `C`. -/
private lemma matrixMulVec_coord_bound_of_entrywiseNorm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {v : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C)
    (hv : ∀ j : ι, ‖v j‖ ≤ C)
    (i : ι) :
    ‖A.mulVec v i‖ ≤ (Fintype.card ι : ℝ) * ‖A‖ * C := by
  -- Expand the product coordinatewise, then bound each summand by the matrix entrywise norm.
  calc
    ‖A.mulVec v i‖ = ‖∑ j, A i j * v j‖ := by
      simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, ‖A i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, ‖A‖ * C := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hEntry : ‖A i j‖ ≤ ‖A‖ :=
        Matrix.norm_entry_le_entrywise_sup_norm A
      calc
        ‖A i j * v j‖ = ‖A i j‖ * ‖v j‖ := norm_mul _ _
        _ ≤ ‖A‖ * C := by
              nlinarith [hEntry, hv j, norm_nonneg (A i j), norm_nonneg (v j), hC, norm_nonneg A]
    _ = (Fintype.card ι : ℝ) * ‖A‖ * C := by
      simp [mul_assoc]

/-- Helper for Chapter12 Lemma 12.1.5: the Euclidean matrix action is bounded by the square of
the dimension times the entrywise matrix norm and the vector norm. -/
private lemma matrixToEuclideanLin_norm_le_entrywiseNorm
    (A : Matrix (Fin n) (Fin n) ℝ)
    (v : LagrangeNewtonPoint n) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ((n : ℝ) ^ (2 : ℕ)) * ‖A‖ * ‖v‖ := by
  have hCoordBound :
      ∀ i : Fin n, ‖(Matrix.toEuclideanLin A v) i‖ ≤ (n : ℝ) * ‖A‖ * ‖v‖ := by
    intro i
    simpa [Matrix.toEuclideanLin_apply, mul_assoc] using
      matrixMulVec_coord_bound_of_entrywiseNorm
        (A := A)
        (hC := norm_nonneg v)
        (hv := fun j ↦ PiLp.norm_apply_le (x := v) j)
        i
  have hCoordNonneg : 0 ≤ (n : ℝ) * ‖A‖ * ‖v‖ := by
    positivity
  have hNormLe :
      ‖Matrix.toEuclideanLin A v‖ ≤ (n : ℝ) * ((n : ℝ) * ‖A‖ * ‖v‖) := by
    -- Convert the coordinatewise action bound into a Euclidean norm bound.
    refine euclideanNorm_le_card_mul_of_coord_le hCoordNonneg ?_
    intro i
    simpa using hCoordBound i
  calc
    ‖Matrix.toEuclideanLin A v‖ ≤ (n : ℝ) * ((n : ℝ) * ‖A‖ * ‖v‖) := hNormLe
    _ = ((n : ℝ) ^ (2 : ℕ)) * ‖A‖ * ‖v‖ := by ring

/-- Helper for Chapter12 Lemma 12.1.5: a tail-only inverse bound is enough for the trial-pair
transport, so the proof need not manufacture the stronger global owner
`method.HasUniformlyBoundedKKTInverse ...`. -/
private lemma stageMerit_antitone_of_noTermination
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    Antitone
      (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))) := by
  -- Compare consecutive recorded merits through the accepted sufficient-decrease step and then
  -- drop the nonnegative contraction factor.
  let stageMerit : ℕ → ℝ :=
    fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))
  have hMeritFunctionEq :
      method.meritFunction = lagrangeNewtonMeritFunction problem :=
    hMethod.meritFunction_eq
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hNotTerminated : ¬ method.terminatedAt (k + 1) :=
    hNoTermination (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
  have hSufficientDecrease :
      lagrangeNewtonSufficientDecrease
        method.meritFunction
        method.beta
        (method.iterate (k + 1))
        (method.multiplier (k + 1))
        (method.pointDirection (k + 1))
        (method.multiplierDirection (k + 1))
        (method.stepSizeAt (k + 1)) :=
    method.sufficientDecrease_at (Nat.succ_le_succ (Nat.zero_le _)) hNotTerminated
  have hPointUpdate :
      method.iterate (k + 2) =
        lagrangeNewtonTrialPoint
          (method.iterate (k + 1))
          (method.pointDirection (k + 1))
          (method.stepSizeAt (k + 1)) :=
    method.iterate_succ_eq_trialPoint (Nat.succ_le_succ (Nat.zero_le _)) hNotTerminated
  have hMultiplierUpdate :
      method.multiplier (k + 2) =
        lagrangeNewtonTrialMultiplier
          (method.multiplier (k + 1))
          (method.multiplierDirection (k + 1))
          (method.stepSizeAt (k + 1)) :=
    method.multiplier_succ_eq_trialMultiplier (Nat.succ_le_succ (Nat.zero_le _)) hNotTerminated
  have hCurrentMeritNonneg : 0 ≤ stageMerit k := by
    -- Rewrite the current merit as the squared residual norm.
    dsimp [stageMerit]
    rw [hMeritFunctionEq, lagrangeNewtonMeritFunction_eq]
    positivity
  have hStepNonneg : 0 ≤ method.stepSizeAt (k + 1) := by
    rw [LagrangeNewtonMethod.stepSizeAt_eq, lagrangeNewtonStepSize_eq]
    positivity
  have hDecrease :
      stageMerit (k + 1) ≤
        (1 - method.beta * method.stepSizeAt (k + 1)) * stageMerit k := by
    -- Rewrite the accepted trial pair as the next recorded stage.
    dsimp [stageMerit]
    rw [lagrangeNewtonSufficientDecrease_iff] at hSufficientDecrease
    simpa [hPointUpdate, hMultiplierUpdate, Nat.add_assoc] using hSufficientDecrease
  have hFactorBound :
      (1 - method.beta * method.stepSizeAt (k + 1)) * stageMerit k ≤ stageMerit k := by
    have hBetaStepNonneg : 0 ≤ method.beta * method.stepSizeAt (k + 1) :=
      mul_nonneg method.beta_mem.1.le hStepNonneg
    nlinarith
  exact hDecrease.trans hFactorBound

/-- Helper for Chapter12 Lemma 12.1.5: the source root-residual map is continuous at every pair
`(xStar, lam)` once the local `C³` hypotheses are restricted to `xStar`. -/
private lemma lagrangeNewtonRootResidual_continuousAt_pair
    (lam : LagrangeNewtonMultiplier m) :
    ContinuousAt
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        lagrangeNewtonRootResidual problem z.1 z.2)
      (xStar, lam) := by
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonPoint n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonPoint n))).trans
      LinearMap.toContinuousLinearMap
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hObjectiveGradientBase :
      ContinuousAt (gradient problem.objective) xStar :=
    objectiveGradient_continuousAt_xStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hConstraintGradientMatrixBase :
      ContinuousAt problem.constraintGradientMatrix xStar :=
    constraintGradientMatrix_continuousAt_xStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hObjectiveGradient :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          gradient problem.objective z.1)
        (xStar, lam) := by
    -- Restrict the objective gradient continuity at `xStar` to the primal coordinate.
    simpa [Function.comp] using
      (ContinuousAt.comp' hObjectiveGradientBase continuous_fst.continuousAt)
  have hConstraintGradientMatrixOnProd :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          problem.constraintGradientMatrix z.1)
        (xStar, lam) := by
    -- Restrict the Jacobian-matrix continuity at `xStar` to the primal coordinate.
    simpa [Function.comp] using
      (ContinuousAt.comp' hConstraintGradientMatrixBase continuous_fst.continuousAt)
  have hConstraintGradientMatrix :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          matrixToCLM (problem.constraintGradientMatrix z.1))
        (xStar, lam) := by
    -- Move the Jacobian matrix through the fixed matrix-to-action linear equivalence.
    simpa [Function.comp] using
      (ContinuousAt.comp' hMatrixToCLMCont.continuousAt hConstraintGradientMatrixOnProd)
  have hConstraintAction :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) z.2)
        (xStar, lam) := by
    -- Evaluate the continuous Jacobian-action field at the varying multiplier coordinate.
    simpa [matrixToCLM] using hConstraintGradientMatrix.clm_apply continuous_snd.continuousAt
  have hConstraintVectorBase :
      ContinuousAt problem.constraintVector xStar :=
    constraintVector_continuousAt_xStar
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hConstraintVector :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ problem.constraintVector z.1)
        (xStar, lam) := by
    -- Restrict the constraint-vector continuity at `xStar` to the primal coordinate.
    simpa [Function.comp] using
      (ContinuousAt.comp' hConstraintVectorBase continuous_fst.continuousAt)
  have hStationarity :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          gradient problem.objective z.1 -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix z.1) z.2)
        (xStar, lam) := by
    -- Package the upper residual block as objective gradient minus Jacobian action.
    simpa using! hObjectiveGradient.sub hConstraintAction
  -- Reassemble the upper stationarity block and the lower constraint block into the root residual.
  simpa [lagrangeNewtonRootResidual_eq] using hStationarity.prodMk hConstraintVector

/-- Helper for Chapter12 Lemma 12.1.5: the source merit function is continuous at every pair
`(xStar, lam)` once the local `C³` hypotheses are restricted to `xStar`. -/
private lemma lagrangeNewtonMeritFunction_continuousAt_pair
    (lam : LagrangeNewtonMultiplier m) :
    ContinuousAt
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        lagrangeNewtonMeritFunction problem z.1 z.2)
      (xStar, lam) := by
  have hResidual :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          lagrangeNewtonRootResidual problem z.1 z.2)
        (xStar, lam) :=
    lagrangeNewtonRootResidual_continuousAt_pair
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lam
  have hResidualToLp :
      ContinuousAt
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          WithLp.toLp 2 (lagrangeNewtonRootResidual problem z.1 z.2))
        (xStar, lam) :=
    (WithLp.prod_continuous_toLp 2 (LagrangeNewtonPoint n)
      (LagrangeNewtonMultiplier m)).continuousAt.comp hResidual
  -- The merit is the squared `L²` norm of the packaged residual.
  simpa [lagrangeNewtonMeritFunction] using! hResidualToLp.norm.pow (2 : ℕ)

/-- Shift convergence by one index. -/
private lemma currentMerit_tendsto_zero_of_shiftedStageMerit
    (hShifted :
      Tendsto
        (fun k : ℕ ↦
          method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1)))
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
      atTop
      (nhds 0) := by
  -- Remove the fixed index shift using the standard `atTop` transport instead of rebuilding a
  -- manual tail argument.
  simpa [Nat.add_comm] using
    (Filter.tendsto_add_atTop_iff_nat 1).1 hShifted

/-- Helper for Chapter12 Lemma 12.1.5: on a completely active run, the source-facing multiplier
projection of `method.sourcePrimalDualIterate` agrees stagewise with the recorded multiplier
sequence `method.multiplier`. -/
private lemma sourceMultiplierProjectionEqOfNoTermination
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    (fun k : ℕ ↦ (method.sourcePrimalDualIterate k).2) = method.multiplier := by
  funext k
  -- On a completely active run, the source pair and the recorded pair agree stagewise, so their
  -- multiplier projections agree as well.
  have hk :=
    sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination k
  simpa [LagrangeNewtonMethod.primalDualIterate_eq] using congrArg Prod.snd hk

/-- Helper for Chapter12 Lemma 12.1.5: once the iterate is inside the local `C³` neighborhoods,
freezing the multiplier at `lambdaStar` removes the centered Jacobian correction term from the
signed-residual normal form. -/
private lemma eventuallyFrozenSignedResidualState_eq_fixedSlice
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    ∀ᶠ k in atTop,
      signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) =
        ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
            (method.iterate k)
        , -problem.constraintVector (method.iterate k) ) := by
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hBallObjectiveC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hBallConstraintC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hEventuallyObjective :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rObjective :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrObjective)
  have hEventuallyConstraint :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rConstraint :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrConstraint)
  filter_upwards [hEventuallyObjective, hEventuallyConstraint] with k hkObjective hkConstraint
  have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective (method.iterate k) := by
    exact
      (hBallObjectiveC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkObjective)).of_le
        (by norm_num)
  have hConstraintVectorC3 :
      ContDiffAt ℝ 3 problem.constraintVector (method.iterate k) :=
    hBallConstraintC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkConstraint)
  have hConstraintC2 :
      ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) (method.iterate k) := by
    intro i
    have hApply :
        ContDiffAt ℝ 3
          (fun v : LagrangeNewtonMultiplier m ↦ v i)
          (problem.constraintVector (method.iterate k)) :=
      (contDiffAt_piLp 2).1 contDiffAt_id i
    have hConstraintC3 :
        ContDiffAt ℝ 3 (problem.constraint i) (method.iterate k) := by
      change
        ContDiffAt ℝ 3
          ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector)
          (method.iterate k)
      simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
        hApply.comp (method.iterate k) hConstraintVectorC3
    exact hConstraintC3.of_le (by norm_num)
  have hGradientEq :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
          (method.iterate k) =
        gradient problem.objective (method.iterate k) -
          Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            lambdaStar :=
    gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
      (problem := problem)
      (x := method.iterate k)
      (lam := lambdaStar)
      hObjectiveC2
      hConstraintC2
  -- Rewrite the signed residual directly at the frozen multiplier, where the centered correction
  -- term vanishes.
  ext
  · rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq]
    rw [hGradientEq]
  · simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq]

/-- Helper for Chapter12 Lemma 12.1.5: the active tail already gives a uniform bound on the
centered multiplier error. This packages the merit bound, the frozen-`lambdaStar` residual tail,
and the local Jacobian lower bound into one reusable tail estimate. -/
private lemma eventually_currentMeritBound
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ᶠ k in atTop,
        method.meritFunction (method.iterate k) (method.multiplier k) ≤ M := by
  let stageMerit : ℕ → ℝ :=
    fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))
  have hMeritAntitone : Antitone stageMerit :=
    stageMerit_antitone_of_noTermination
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hNoTermination
  refine ⟨stageMerit 0, ?_, ?_⟩
  · -- The stage-`1` merit is itself a squared residual norm.
    dsimp [stageMerit]
    rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq]
    positivity
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hBound : stageMerit (k - 1) ≤ stageMerit 0 :=
      hMeritAntitone (Nat.zero_le _)
    -- Reindex the bounded shifted stage-merit sequence back to the original tail.
    simpa [stageMerit, Nat.sub_add_cancel hk, Nat.succ_eq_add_one, Nat.add_assoc] using hBound

/-- Helper for Chapter12 Lemma 12.1.5: the active tail already gives a uniform bound on the
centered multiplier error. This packages the merit bound, the frozen-`lambdaStar` residual tail,
and the local Jacobian lower bound into one reusable tail estimate. -/
private lemma eventuallyMultiplierError_boundedTail
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ k in atTop, ‖method.multiplier k - lambdaStar‖ ≤ R := by
  rcases
      eventually_currentMeritBound
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hNoTermination with
    ⟨M, hM_nonneg, hMeritBound⟩
  rcases
      constraintGradientMatrix_hasUniformLowerBound_near_xStar_centered
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient with
    ⟨r, κ, hr_pos, hκ_pos, hLowerBound⟩
  have hIterateBall :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar r :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hr_pos)
  have hActualNormalForm :
      ∀ᶠ k in atTop,
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) =
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) +
            ( -Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)
            , (0 : LagrangeNewtonMultiplier m) ) :=
    eventually_signedResidualState_normalForm_at_iterate
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
  have hFrozenStateEq :
      ∀ᶠ k in atTop,
        signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) =
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) :=
    eventuallyFrozenSignedResidualState_eq_fixedSlice
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hFrozenResidualTail :
      Tendsto
        (fun k ↦ signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar))
        atTop
        (nhds 0) :=
    signedLagrangeNewtonResidualState_at_actualTail_tendsto_zero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hFrozenNormBound :
      ∀ᶠ k in atTop,
        ‖signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ ≤ 1 := by
    have hFrozenNormLt :
        ∀ᶠ k in atTop,
          ‖signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hFrozenResidualTail.eventually
          (Metric.ball_mem_nhds
            (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)
            zero_lt_one)
    filter_upwards [hFrozenNormLt] with k hk
    exact le_of_lt hk
  refine ⟨(Real.sqrt M + 1) / κ, by positivity, ?_⟩
  filter_upwards
      [hIterateBall, hMeritBound, hActualNormalForm, hFrozenStateEq, hFrozenNormBound] with
    k hkBall hkMerit hkActualNormal hkFrozenEq hkFrozenNorm
  have hRootResidualNormSq :
      ‖WithLp.toLp 2
          (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))‖ ^ (2 : ℕ) ≤
        M := by
    rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq] at hkMerit
    simpa [pow_two] using hkMerit
  have hRootResidualNormBound :
      ‖WithLp.toLp 2
          (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))‖ ≤
        Real.sqrt M := by
    exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).1 <| by
      simpa [pow_two, Real.sq_sqrt hM_nonneg] using hRootResidualNormSq
  have hResidualNormBound :
      ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖ ≤
        Real.sqrt M := by
    refine le_trans ?_ hRootResidualNormBound
    -- Compare the signed residual product norm with the root-residual `L²` norm coordinatewise.
    rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, Prod.norm_def]
    refine max_le_iff.mpr ?_
    constructor
    · simpa using
        (WithLp.norm_fst_le
          (LagrangeNewtonPoint n)
          (WithLp.toLp 2
            (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))))
    · simpa [norm_neg] using
        (WithLp.norm_snd_le
          (LagrangeNewtonPoint n)
          (WithLp.toLp 2
            (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))))
  have hCorrectionEq :
      ( -Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)
      , (0 : LagrangeNewtonMultiplier m) ) =
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
          signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) := by
    calc
      ( -Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)
      , (0 : LagrangeNewtonMultiplier m) ) =
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
            ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
                (method.iterate k)
            , -problem.constraintVector (method.iterate k) ) := by
              rw [hkActualNormal]
              ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ =
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
            signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) := by
              rw [hkFrozenEq]
  have hCorrectionNormBound :
      ‖Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)‖ ≤
        Real.sqrt M + 1 := by
    have hPairNormBound :
        ‖( -Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)
        , (0 : LagrangeNewtonMultiplier m) )‖ ≤
          Real.sqrt M + 1 := by
      calc
        ‖( -Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)
        , (0 : LagrangeNewtonMultiplier m) )‖
            =
          ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
              signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ := by
                rw [hCorrectionEq]
        _ ≤
            ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖ +
              ‖signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ := by
                simpa using norm_sub_le _ _
        _ ≤ Real.sqrt M + 1 := by
              linarith
    have hNegNormBound :
        ‖-Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ ≤
          Real.sqrt M + 1 := by
      simpa [Prod.norm_def] using hPairNormBound
    have hCorrectionActionBoundSymm :
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            lambdaStar +
          -Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k)‖ ≤
          Real.sqrt M + 1 := by
      simpa [sub_eq_add_neg] using hNegNormBound
    have hCorrectionActionBound :
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k) +
          -Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            lambdaStar‖ ≤
          Real.sqrt M + 1 := by
      have hTmp := hCorrectionActionBoundSymm
      have hComm :
          ‖Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              lambdaStar +
            -Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              (method.multiplier k)‖ =
            ‖Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k) +
              -Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                lambdaStar‖ := by
        calc
          ‖Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              lambdaStar +
            -Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              (method.multiplier k)‖
              =
            ‖-(Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                lambdaStar +
              -Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k))‖ := by
                  rw [norm_neg]
          _ =
            ‖Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k) +
              -Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                lambdaStar‖ := by
                  simp [add_assoc, add_left_comm, add_comm]
      exact hComm ▸ hTmp
    have hDiffBound :
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ ≤
          Real.sqrt M + 1 := by
      simpa [ContinuousLinearMap.map_sub, sub_eq_add_neg] using hCorrectionActionBound
    exact hDiffBound
  have hLower :
      κ * ‖method.multiplier k - lambdaStar‖ ≤
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ :=
    hLowerBound (method.iterate k) (method.multiplier k) hkBall
  have hUpperDiv :
      ‖method.multiplier k - lambdaStar‖ ≤
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ / κ :=
    (le_div_iff₀ hκ_pos).2 <| by
      simpa [mul_comm] using hLower
  calc
    ‖method.multiplier k - lambdaStar‖
        ≤
      ‖Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)‖ / κ :=
      hUpperDiv
    _ ≤ (Real.sqrt M + 1) / κ := by
          gcongr

/-- Helper for Chapter12 Lemma 12.1.5: once a selected active tail has a uniform live derivative
inverse bound, the normalized Step-2 solve transports the frozen-`lambdaStar` residual decay to
the shifted unknown owner `(δx_k, λ_k + δλ_k - lambdaStar)`. This isolates the norm transport
from the still-missing selected-tail inverse estimate. -/
private lemma selectedShiftedUnknown_tendsto_zero_of_selectedInverse
    {χ : ℕ → ℕ}
    {inverseBound : ℝ}
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hInverseBoundNonneg : 0 ≤ inverseBound)
    (hSelectedIterateTendsto :
      Tendsto (fun k : ℕ ↦ method.iterate (χ k + 1)) atTop (nhds xStar))
    (hSelectedInverse :
      ∀ᶠ k in atTop,
        (fderiv ℝ (signedLagrangeNewtonResidualState problem)
            (method.primalDualIterate (χ k + 1))).IsInvertible ∧
          ‖(fderiv ℝ (signedLagrangeNewtonResidualState problem)
              (method.primalDualIterate (χ k + 1))).inverse‖ ≤
            inverseBound) :
    Tendsto
      (fun k : ℕ ↦
        ( method.pointDirection (χ k + 1)
        , method.multiplier (χ k + 1) + method.multiplierDirection (χ k + 1) -
            lambdaStar ))
      atTop
      (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))) := by
  let F := signedLagrangeNewtonResidualState problem
  let shiftedUnknown :
      ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k ↦
      ( method.pointDirection (χ k + 1)
      , method.multiplier (χ k + 1) + method.multiplierDirection (χ k + 1) - lambdaStar )
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hObjectiveBallC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hSelectedObjective :
      ∀ᶠ k in atTop, method.iterate (χ k + 1) ∈ Metric.ball xStar rObjective :=
    hSelectedIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrObjective)
  have hSelectedConstraint :
      ∀ᶠ k in atTop, method.iterate (χ k + 1) ∈ Metric.ball xStar rConstraint :=
    hSelectedIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrConstraint)
  have hSelectedResidualZero :
      Tendsto
        (fun k ↦ signedLagrangeNewtonResidualState problem (method.iterate (χ k + 1), lambdaStar))
        atTop
        (nhds 0) := by
    have hUpperContinuous :
        ContinuousAt
          (fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).1)
          xStar := by
      -- The upper residual block is the gradient term minus the frozen Jacobian action.
      simpa [lagrangeNewtonRootResidual_eq] using!
        (objectiveGradient_continuousAt_xStar
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn')
          (hConstraintContDiffOn := hConstraintContDiffOn')
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)).sub
          (constraintGradientMatrix_mul_lambdaStar_continuousAt_xStar
            (method := method)
            (xStar := xStar)
            (lambdaStar := lambdaStar)
            (problem := problem)
            (hMethod := hMethod)
            (hObjectiveContDiffOn := hObjectiveContDiffOn')
            (hConstraintContDiffOn := hConstraintContDiffOn')
            (hSourceIterateTendsto := hSourceIterateTendsto)
            (hFullColumnRank := hFullColumnRank)
            (hSecondOrderSufficient := hSecondOrderSufficient))
    have hLowerContinuous :
        ContinuousAt
          (fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).2)
          xStar := by
      -- The lower residual block is the equality-constraint vector itself.
      simpa [lagrangeNewtonRootResidual_eq] using
        constraintVector_continuousAt_xStar
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn')
          (hConstraintContDiffOn := hConstraintContDiffOn')
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
    have hKKT :=
      kktPoint_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
    have hUpperAtStar :
        (lagrangeNewtonRootResidual problem xStar lambdaStar).1 = 0 := by
      have hStationarity := hKKT.stationarity
      -- Rewrite root stationarity into the concrete upper frozen-residual owner.
      rw [gradientLagrangian_eq_objective_sub_constraintGradientMatrix_at
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lambdaStar] at hStationarity
      simpa [lagrangeNewtonRootResidual_eq] using hStationarity
    have hLowerAtStar :
        (lagrangeNewtonRootResidual problem xStar lambdaStar).2 = 0 := by
      -- Feasibility kills the lower frozen-residual block at the root.
      ext i
      exact (problem.mem_feasibleSet_iff xStar).1 hKKT.feasible i
    have hResidual :
        Tendsto
          (fun k ↦ lagrangeNewtonRootResidual problem (method.iterate (χ k + 1)) lambdaStar)
          atTop
          (nhds 0) := by
      have hUpper :
          Tendsto
            (fun k ↦ (lagrangeNewtonRootResidual problem (method.iterate (χ k + 1)) lambdaStar).1)
            atTop
            (nhds 0) := by
        change
          Tendsto
            (((fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).1) ∘
                fun k ↦ method.iterate (χ k + 1)))
            atTop
            (nhds 0)
        simpa [Function.comp, hUpperAtStar] using hUpperContinuous.tendsto.comp hSelectedIterateTendsto
      have hLower :
          Tendsto
            (fun k ↦ (lagrangeNewtonRootResidual problem (method.iterate (χ k + 1)) lambdaStar).2)
            atTop
            (nhds 0) := by
        change
          Tendsto
            (((fun x : LagrangeNewtonPoint n ↦ (lagrangeNewtonRootResidual problem x lambdaStar).2) ∘
                fun k ↦ method.iterate (χ k + 1)))
            atTop
            (nhds 0)
        simpa [Function.comp, hLowerAtStar] using hLowerContinuous.tendsto.comp hSelectedIterateTendsto
      change
        Tendsto
          (fun k ↦ lagrangeNewtonRootResidual problem (method.iterate (χ k + 1)) lambdaStar)
          atTop
          (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
      simpa [lagrangeNewtonRootResidual_eq, nhds_prod_eq] using Filter.Tendsto.prodMk hUpper hLower
    have hSignedAtZero :
        Tendsto
          (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ (z.1, -z.2))
          (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
          (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))) := by
      -- The signed residual is the root residual with a continuous sign flip on the lower block.
      have hFst :
          Tendsto
            (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
            (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
            (nhds (0 : LagrangeNewtonPoint n)) :=
        (continuous_fst.continuousAt :
          ContinuousAt
            (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ z.1)
            ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))).tendsto
      have hNegSnd :
          Tendsto
            (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ -z.2)
            (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
            (nhds (0 : LagrangeNewtonMultiplier m)) := by
        simpa using!
          (continuous_snd.neg.continuousAt :
            ContinuousAt
              (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ -z.2)
              ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m))).tendsto
      simpa [nhds_prod_eq] using Filter.Tendsto.prodMk hFst hNegSnd
    change
      Tendsto
        (((fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦ (z.1, -z.2)) ∘
            fun k ↦ lagrangeNewtonRootResidual problem (method.iterate (χ k + 1)) lambdaStar))
        atTop
        (nhds ((0 : LagrangeNewtonPoint n), (0 : LagrangeNewtonMultiplier m)))
    simpa [Function.comp, signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual] using
      hSignedAtZero.comp hResidual
  have hShiftedNormBound :
      ∀ᶠ k in atTop,
        ‖shiftedUnknown k‖ ≤
          inverseBound *
            ‖signedLagrangeNewtonResidualState problem (method.iterate (χ k + 1), lambdaStar)‖ := by
    filter_upwards [hSelectedObjective, hSelectedConstraint, hSelectedInverse] with
      k hkObjective hkConstraint hInv
    let x : LagrangeNewtonPoint n := method.iterate (χ k + 1)
    let lam : LagrangeNewtonMultiplier m := method.multiplier (χ k + 1)
    let p : LagrangeNewtonPoint n := method.pointDirection (χ k + 1)
    let v : LagrangeNewtonMultiplier m :=
      method.multiplier (χ k + 1) + method.multiplierDirection (χ k + 1) - lambdaStar
    let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
    let A := problem.constraintGradientMatrix x
    have hObjectiveC2 :
        ContDiffAt ℝ 2 problem.objective x := by
      -- Restrict the objective `C³` neighborhood to the selected live base point.
      exact
        (hObjectiveBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkObjective)).of_le
          (by norm_num)
    have hConstraintVectorC3 :
        ContDiffAt ℝ 3 problem.constraintVector x :=
      hConstraintBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkConstraint)
    have hConstraintC2 :
        ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
      intro i
      -- Project the vector-valued constraint regularity to each scalar coordinate.
      exact
        (constraintContDiffAt_of_constraintVectorContDiffAt
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn')
          (hConstraintContDiffOn := hConstraintContDiffOn')
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
          (x := x)
          hConstraintVectorC3
          i).of_le (by norm_num)
    have hSolve :
        (method.kktMatrixAt problem
            (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
            (χ k + 1)).mulVec
          (Sum.elim p v) =
            Sum.elim
              (-(signedLagrangeNewtonResidual problem x lambdaStar).1)
              (-(signedLagrangeNewtonResidual problem x lambdaStar).2) := by
      -- Read the active selected stage in the already normalized signed-residual owner.
      simpa [x, lam, p, v, W, A, shiftedUnknown] using
        activeStage_shiftedDirectionEquation_asSignedResidualSolveAtLambdaStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
          (hk := Nat.succ_le_succ (Nat.zero_le _))
          (hNotTerminated := hNoTermination (χ k + 1) (Nat.succ_le_succ (Nat.zero_le _)))
    have hSystem :
        SatisfiesEqualityConstrainedQpKKTSystem
          W
          A
          (-(signedLagrangeNewtonResidual problem x lambdaStar).1)
          (-(signedLagrangeNewtonResidual problem x lambdaStar).2)
          p
          v :=
      (kktMatrix_mulVec_sumElim_iff
        W
        A
        (-(signedLagrangeNewtonResidual problem x lambdaStar).1)
        (-(signedLagrangeNewtonResidual problem x lambdaStar).2)
        p
        v).1 <| by
          simpa [x, lam, p, v, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
            EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using hSolve
    have hDerivativeImage :
        fderiv ℝ F (method.primalDualIterate (χ k + 1)) (p, v) =
          (-(signedLagrangeNewtonResidual problem x lambdaStar).1,
            -(signedLagrangeNewtonResidual problem x lambdaStar).2) := by
      -- Collapse the live derivative application through the exact KKT-system solve.
      simpa [F, x, lam, p, v, LagrangeNewtonMethod.primalDualIterate_eq] using
        signedResidualStateFDeriv_apply_eq_of_kktSystem
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn')
          (hConstraintContDiffOn := hConstraintContDiffOn')
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
          (x := x)
          (lam := lam)
          (p := p)
          (v := v)
          (rhs₁ := (-(signedLagrangeNewtonResidual problem x lambdaStar).1))
          (rhs₂ := (-(signedLagrangeNewtonResidual problem x lambdaStar).2))
          hObjectiveC2
          hConstraintC2
          hSystem
    have hProdBound :
        ‖shiftedUnknown k‖ ≤
          inverseBound *
            ‖signedLagrangeNewtonResidualState problem (x, lambdaStar)‖ := by
      calc
        ‖shiftedUnknown k‖ = ‖(p, v)‖ := by
          simp [shiftedUnknown, p, v]
        _ ≤
            ‖(fderiv ℝ F (method.primalDualIterate (χ k + 1))).inverse‖ *
              ‖fderiv ℝ F (method.primalDualIterate (χ k + 1)) (p, v)‖ := by
                exact
                  norm_le_inverseNorm_mul_image
                    (fderiv ℝ F (method.primalDualIterate (χ k + 1)))
                    hInv.1
                    (p, v)
        _ ≤ inverseBound *
            ‖fderiv ℝ F (method.primalDualIterate (χ k + 1)) (p, v)‖ := by
              gcongr
              exact hInv.2
        _ = inverseBound *
            ‖(-(signedLagrangeNewtonResidual problem x lambdaStar).1,
                -(signedLagrangeNewtonResidual problem x lambdaStar).2)‖ := by
              rw [hDerivativeImage]
        _ = inverseBound * ‖signedLagrangeNewtonResidualState problem (x, lambdaStar)‖ := by
              simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual]
    simpa [x] using hProdBound
  have hScaledResidualZero :
      Tendsto
        (fun k ↦
          inverseBound *
            ‖signedLagrangeNewtonResidualState problem (method.iterate (χ k + 1), lambdaStar)‖)
        atTop
        (nhds 0) := by
    -- Scale the selected signed-residual norm tail by the fixed inverse bound.
    simpa using hSelectedResidualZero.norm.const_mul inverseBound
  have hShiftedNormZero :
      Tendsto (fun k ↦ ‖shiftedUnknown k‖) atTop (nhds 0) := by
    -- Squeeze the shifted-unknown norm between `0` and the scaled residual norm.
    exact
      squeeze_zero'
        (Eventually.of_forall fun k ↦ norm_nonneg _)
        hShiftedNormBound
        hScaledResidualZero
  -- Conclude the selected shifted unknown itself tends to zero from the norm decay.
  exact tendsto_zero_iff_norm_tendsto_zero.2 hShiftedNormZero

/-- Helper for Chapter12 Lemma 12.1.5: once the iterate is inside the local `C³` neighborhoods,
freezing the multiplier at `lambdaStar` removes the centered Jacobian correction term from the
signed-residual normal form. -/
private lemma eventually_signedResidualState_at_lambdaStar_eq_frozenState
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    ∀ᶠ k in atTop,
      signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) =
        ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
            (method.iterate k)
        , -problem.constraintVector (method.iterate k) ) := by
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hBallObjectiveC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hBallConstraintC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hEventuallyObjective :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rObjective :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrObjective)
  have hEventuallyConstraint :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rConstraint :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrConstraint)
  filter_upwards [hEventuallyObjective, hEventuallyConstraint] with k hkObjective hkConstraint
  have hObjectiveC2 : ContDiffAt ℝ 2 problem.objective (method.iterate k) := by
    exact
      (hBallObjectiveC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkObjective)).of_le
        (by norm_num)
  have hConstraintVectorC3 :
      ContDiffAt ℝ 3 problem.constraintVector (method.iterate k) :=
    hBallConstraintC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkConstraint)
  have hConstraintC2 :
      ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) (method.iterate k) := by
    intro i
    have hApply :
        ContDiffAt ℝ 3
          (fun v : LagrangeNewtonMultiplier m ↦ v i)
          (problem.constraintVector (method.iterate k)) :=
      (contDiffAt_piLp 2).1 contDiffAt_id i
    have hConstraintC3 :
        ContDiffAt ℝ 3 (problem.constraint i) (method.iterate k) := by
      change
        ContDiffAt ℝ 3
          ((fun v : LagrangeNewtonMultiplier m ↦ v.ofLp i) ∘ problem.constraintVector)
          (method.iterate k)
      simpa [Function.comp, EqualityConstrainedProblem.constraintVector] using
        hApply.comp (method.iterate k) hConstraintVectorC3
    exact hConstraintC3.of_le (by norm_num)
  have hGradientEq :
      gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
          (method.iterate k) =
        gradient problem.objective (method.iterate k) -
          Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            lambdaStar :=
    gradientLagrangian_eq_sub_constraintAction_of_contDiffAt
      (problem := problem)
      (x := method.iterate k)
      (lam := lambdaStar)
      hObjectiveC2
      hConstraintC2
  -- Rewrite the signed residual directly at the frozen multiplier, where the centered correction
  -- term vanishes.
  ext
  · rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq]
    rw [hGradientEq]
  · simp [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
      lagrangeNewtonRootResidual_eq]

/-- Helper for Chapter12 Lemma 12.1.5: the active tail already gives a uniform bound on the
centered multiplier error. This packages the merit bound, the frozen-`lambdaStar` residual tail,
and the local Jacobian lower bound into one reusable tail estimate. -/
private lemma eventually_multiplierError_bounded
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ k in atTop, ‖method.multiplier k - lambdaStar‖ ≤ R := by
  rcases
      eventually_currentMeritBound
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hNoTermination with
    ⟨M, hM_nonneg, hMeritBound⟩
  rcases
      constraintGradientMatrix_hasUniformLowerBound_near_xStar_centered
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient with
    ⟨r, κ, hr_pos, hκ_pos, hLowerBound⟩
  have hIterateBall :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar r :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hr_pos)
  have hActualNormalForm :
      ∀ᶠ k in atTop,
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) =
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) +
            ( -Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)
            , (0 : LagrangeNewtonMultiplier m) ) :=
    eventually_signedResidualState_normalForm_at_iterate
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
  have hFrozenStateEq :
      ∀ᶠ k in atTop,
        signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) =
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) :=
    eventually_signedResidualState_at_lambdaStar_eq_frozenState
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hFrozenResidualTail :
      Tendsto
        (fun k ↦ signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar))
        atTop
        (nhds 0) :=
    signedLagrangeNewtonResidualState_at_actualTail_tendsto_zero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hFrozenNormBound :
      ∀ᶠ k in atTop,
        ‖signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ ≤ 1 := by
    have hFrozenNormLt :
        ∀ᶠ k in atTop,
          ‖signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hFrozenResidualTail.eventually
          (Metric.ball_mem_nhds
            (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)
            zero_lt_one)
    filter_upwards [hFrozenNormLt] with k hk
    exact le_of_lt hk
  refine ⟨(Real.sqrt M + 1) / κ, by positivity, ?_⟩
  filter_upwards
      [hIterateBall, hMeritBound, hActualNormalForm, hFrozenStateEq, hFrozenNormBound] with
    k hkBall hkMerit hkActualNormal hkFrozenEq hkFrozenNorm
  have hMeritSq :
      ‖WithLp.toLp 2
          (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))‖ ^ (2 : ℕ)
        ≤ M := by
    rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq] at hkMerit
    exact hkMerit
  have hLpResidualNorm :
      ‖WithLp.toLp 2
          (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))‖ ≤
        Real.sqrt M := by
    have hSq :
        ‖WithLp.toLp 2
            (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))‖ ^ 2 ≤
          (Real.sqrt M) ^ 2 := by
      simpa [Real.sq_sqrt hM_nonneg] using hMeritSq
    exact
      (sq_le_sq₀
        (norm_nonneg
          (WithLp.toLp 2
            (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))))
        (Real.sqrt_nonneg M)).1 <| by
          simpa [pow_two] using hSq
  have hCurrentResidualNorm :
      ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖ ≤
        Real.sqrt M := by
    have hProductLe :
        ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖ ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))‖ := by
      rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, Prod.norm_def]
      refine max_le_iff.mpr ?_
      constructor
      · simpa using
          (WithLp.norm_fst_le (LagrangeNewtonPoint n)
            (WithLp.toLp 2
              (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))))
      · simpa [norm_neg] using
          (WithLp.norm_snd_le (LagrangeNewtonPoint n)
            (WithLp.toLp 2
              (lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k))))
    exact hProductLe.trans hLpResidualNorm
  have hCorrectionEq :
      (-(Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)),
        (0 : LagrangeNewtonMultiplier m)) =
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
          signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) := by
    calc
      (-(Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)),
        (0 : LagrangeNewtonMultiplier m))
          =
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) := by
            rw [hkActualNormal]
            ext <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ =
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
          signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) := by
            rw [hkFrozenEq]
  have hCorrectionNorm :
      ‖((-(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar))),
          (0 : LagrangeNewtonMultiplier m))‖ ≤
        Real.sqrt M + 1 := by
    calc
      ‖((-(Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar))),
          (0 : LagrangeNewtonMultiplier m))‖
          =
        ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
            signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ := by
              rw [hCorrectionEq]
      _ ≤ ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖ +
            ‖signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)‖ := by
              exact norm_sub_le _ _
      _ ≤ Real.sqrt M + 1 := by
            nlinarith [hCurrentResidualNorm, hkFrozenNorm, Real.sqrt_nonneg M]
  have hActionNorm :
      ‖Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)‖ ≤
        Real.sqrt M + 1 := by
    let correctionPair :
        LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
      (-(Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)),
        (0 : LagrangeNewtonMultiplier m))
    have hFirstCoordLe :
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ ≤
          ‖correctionPair‖ := by
      calc
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖
            =
          ‖-(Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar))‖ := by
              rw [norm_neg]
        _ = ‖correctionPair.1‖ := by
              simp [correctionPair]
        _ ≤ ‖correctionPair‖ := norm_fst_le correctionPair
    calc
      ‖Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)‖
          ≤
        ‖correctionPair‖ := by
          exact hFirstCoordLe
      _ ≤ Real.sqrt M + 1 := hCorrectionNorm
  have hMultiplierLower :
      κ * ‖method.multiplier k - lambdaStar‖ ≤
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ :=
    hLowerBound (method.iterate k) (method.multiplier k) hkBall
  have hFinal :
      κ * ‖method.multiplier k - lambdaStar‖ ≤ Real.sqrt M + 1 :=
    hMultiplierLower.trans hActionNorm
  exact (le_div_iff₀ hκ_pos).2 <| by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hFinal

/-- Helper for Chapter12 Lemma 12.1.5: once the current-owner merit tends to `0`, the signed
residual state on the actual primal-dual tail also tends to `0`. -/
private lemma currentSignedResidualState_tendsto_zero_of_currentMeritZero
    (hCurrentMeritZero :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k))
      atTop
      (nhds 0) := by
  have hCurrentResidualNormSq :
      Tendsto
        (fun k : ℕ ↦
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual
                problem
                (method.iterate k)
                (method.multiplier k))‖ ^ (2 : ℕ))
        atTop
        (nhds 0) := by
    -- Rewrite the recorded merit into the squared root-residual norm once before taking square
    -- roots.
    simpa [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq] using hCurrentMeritZero
  have hCurrentResidualNorm :
      Tendsto
        (fun k : ℕ ↦
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual
                problem
                (method.iterate k)
                (method.multiplier k))‖)
        atTop
        (nhds 0) := by
    -- The square-root map transports the vanishing squared merit back to the residual norm.
    have hSqrt :
        Tendsto
          (fun k : ℕ ↦
            Real.sqrt
              (‖WithLp.toLp 2
                  (lagrangeNewtonRootResidual
                    problem
                    (method.iterate k)
                    (method.multiplier k))‖ ^ (2 : ℕ)))
          atTop
          (nhds 0) := by
      change
        Tendsto
          (((fun x : ℝ ↦ Real.sqrt x) ∘
              fun k : ℕ ↦
                ‖WithLp.toLp 2
                    (lagrangeNewtonRootResidual
                      problem
                      (method.iterate k)
                      (method.multiplier k))‖ ^ (2 : ℕ)))
          atTop
          (nhds 0)
      simpa using
        (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp
          hCurrentResidualNormSq
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hSqrt
  have hCurrentSignedResidualNorm :
      Tendsto
        (fun k : ℕ ↦
          ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖)
        atTop
        (nhds 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) ?_ hCurrentResidualNorm
    intro k
    have hProductLe :
        ‖signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k)‖ ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual
                problem
                (method.iterate k)
                (method.multiplier k))‖ := by
      -- Compare the product norm of the signed residual with the ambient `L²` norm of the root
      -- residual coordinatewise.
      rw [signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual, Prod.norm_def]
      refine max_le_iff.mpr ?_
      constructor
      · simpa using
          (WithLp.norm_fst_le
            (LagrangeNewtonPoint n)
            (WithLp.toLp 2
              (lagrangeNewtonRootResidual
                problem
                (method.iterate k)
                (method.multiplier k))))
      · simpa [norm_neg] using
          (WithLp.norm_snd_le
            (LagrangeNewtonPoint n)
            (WithLp.toLp 2
              (lagrangeNewtonRootResidual
                problem
                (method.iterate k)
                (method.multiplier k))))
    exact hProductLe
  -- Return from the norm formulation to the product-space convergence statement.
  exact tendsto_zero_iff_norm_tendsto_zero.2 hCurrentSignedResidualNorm

/-- Helper for Chapter12 Lemma 12.1.5: if the actual signed-residual tail tends to `0`, then the
recorded Chapter 12 merit also tends to `0`. -/
private lemma multiplier_tendsto_lambdaStar_of_actualResidualZero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hActualResidualZero :
      Tendsto
        (fun k : ℕ ↦
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k))
        atTop
        (nhds 0)) :
    Tendsto method.multiplier atTop (nhds lambdaStar) := by
  rcases
      constraintGradientMatrix_hasUniformLowerBound_near_xStar_centered
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient with
    ⟨r, κ, hr_pos, hκ_pos, hLowerBound⟩
  have hIterateBall :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar r :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hr_pos)
  have hActualNormalForm :
      ∀ᶠ k in atTop,
        signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) =
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) +
            ( -Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)
            , (0 : LagrangeNewtonMultiplier m) ) :=
    eventually_signedResidualState_normalForm_at_iterate
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
  have hFrozenStateEq :
      ∀ᶠ k in atTop,
        signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) =
          ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
              (method.iterate k)
          , -problem.constraintVector (method.iterate k) ) :=
    eventually_signedResidualState_at_lambdaStar_eq_frozenState
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hFrozenResidualTail :
      Tendsto
        (fun k : ℕ ↦ signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar))
        atTop
        (nhds 0) :=
    signedLagrangeNewtonResidualState_at_actualTail_tendsto_zero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  let correctionPair : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k ↦
      (-(Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate k))
          (method.multiplier k - lambdaStar)),
        (0 : LagrangeNewtonMultiplier m))
  have hCorrectionEq :
      ∀ᶠ k in atTop,
        correctionPair k =
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
            signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) := by
    filter_upwards [hActualNormalForm, hFrozenStateEq] with k hkActual hkFrozen
    calc
      correctionPair k =
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
            ( gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar)
                (method.iterate k)
            , -problem.constraintVector (method.iterate k) ) := by
              rw [hkActual]
              ext <;> simp [correctionPair, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ =
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
            signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar) := by
              rw [hkFrozen]
  have hCorrectionTail : Tendsto correctionPair atTop (nhds 0) := by
    -- Subtract the frozen signed-residual tail from the actual one, then rewrite to the centered
    -- Jacobian-action correction.
    have hDiffTail :
        Tendsto
          (fun k : ℕ ↦
            signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
              signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar))
          atTop
          (nhds 0) := by
      simpa using hActualResidualZero.sub hFrozenResidualTail
    have hCorrectionEq' :
        (fun k : ℕ ↦ correctionPair k) =ᶠ[atTop]
          (fun k : ℕ ↦
            signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k) -
              signedLagrangeNewtonResidualState problem (method.iterate k, lambdaStar)) :=
      hCorrectionEq
    exact Tendsto.congr' hCorrectionEq'.symm hDiffTail
  have hCorrectionNorm :
      Tendsto (fun k : ℕ ↦ ‖correctionPair k‖) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 hCorrectionTail
  have hActionNorm :
      Tendsto
        (fun k : ℕ ↦
          ‖Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              (method.multiplier k - lambdaStar)‖)
        atTop
        (nhds 0) := by
    refine squeeze_zero (fun k ↦ norm_nonneg _) ?_ hCorrectionNorm
    intro k
    have hFirstCoordLe :
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖ ≤
          ‖correctionPair k‖ := by
      calc
        ‖Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate k))
            (method.multiplier k - lambdaStar)‖
            =
          ‖-(Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate k))
              (method.multiplier k - lambdaStar))‖ := by
                rw [norm_neg]
        _ = ‖(correctionPair k).1‖ := by
              simp [correctionPair]
        _ ≤ ‖correctionPair k‖ := norm_fst_le (correctionPair k)
    exact hFirstCoordLe
  have hScaledActionNorm :
      Tendsto
        (fun k : ℕ ↦
          (1 / κ) *
            ‖Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)‖)
        atTop
        (nhds 0) := by
    -- Scale the vanishing action norm by the fixed reciprocal lower-bound constant.
    simpa using (tendsto_const_nhds.mul hActionNorm)
  have hMultiplierErrorNorm :
      Tendsto (fun k : ℕ ↦ ‖method.multiplier k - lambdaStar‖) atTop (nhds 0) := by
    have hUpperEventually :
        ∀ᶠ k in atTop,
          ‖method.multiplier k - lambdaStar‖ ≤
            (1 / κ) *
              ‖Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (method.iterate k))
                  (method.multiplier k - lambdaStar)‖ := by
      filter_upwards [hIterateBall] with k hkBall
      have hLower :
          κ * ‖method.multiplier k - lambdaStar‖ ≤
            ‖Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)‖ :=
        hLowerBound (method.iterate k) (method.multiplier k) hkBall
      have hLower' :
          ‖method.multiplier k - lambdaStar‖ * κ ≤
            ‖Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)‖ := by
        simpa [mul_comm] using hLower
      have hUpperDiv :
          ‖method.multiplier k - lambdaStar‖ ≤
            ‖Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate k))
                (method.multiplier k - lambdaStar)‖ / κ :=
        (le_div_iff₀ hκ_pos).2 hLower'
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hUpperDiv
    exact
      squeeze_zero'
        (Eventually.of_forall fun k ↦ norm_nonneg _)
        hUpperEventually
        hScaledActionNorm
  -- Rewrite norm convergence of the centered multiplier tail back to convergence to
  -- `lambdaStar`.
  exact (tendsto_iff_norm_sub_tendsto_zero).2 hMultiplierErrorNorm

/-- Helper for Chapter12 Lemma 12.1.5: if the actual signed-residual tail already tends to `0`,
then the actual primal-dual pair converges to the fixed root `(xStar, lambdaStar)`. -/
private lemma actualPair_tendsto_root_of_actualResidualZero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hActualResidualZero :
      Tendsto
        (fun k : ℕ ↦
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k))
        atTop
        (nhds 0)) :
    Tendsto method.primalDualIterate atTop (nhds (xStar, lambdaStar)) := by
  have hMultiplierTendsto :
      Tendsto method.multiplier atTop (nhds lambdaStar) :=
    multiplier_tendsto_lambdaStar_of_actualResidualZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hActualResidualZero
  -- Pair the given primal convergence with the multiplier convergence transported from the
  -- vanishing actual signed-residual tail.
  change Tendsto (fun k : ℕ ↦ (method.iterate k, method.multiplier k)) atTop
    (nhds (xStar, lambdaStar))
  simpa [nhds_prod_eq] using hIterateTendsto.prodMk_nhds hMultiplierTendsto

/-- Helper for Chapter12 Lemma 12.1.5: if the current-owner merit tends to `0`, then the actual
multiplier tail converges to the unique root multiplier `lambdaStar`. -/
private lemma actualPair_tendsto_root_of_currentMeritZero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hCurrentMeritZero :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
      atTop
      (nhds 0)) :
    Tendsto method.primalDualIterate atTop (nhds (xStar, lambdaStar)) := by
  have hActualResidualZero :
      Tendsto
        (fun k : ℕ ↦
          signedLagrangeNewtonResidualState problem (method.iterate k, method.multiplier k))
        atTop
        (nhds 0) :=
    currentSignedResidualState_tendsto_zero_of_currentMeritZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hCurrentMeritZero
  -- Route correction: once the actual signed-residual tail is known to vanish, reuse the
  -- dedicated actual-owner transport instead of duplicating the multiplier/root convergence
  -- argument under the current-merit owner.
  exact
    actualPair_tendsto_root_of_actualResidualZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hActualResidualZero

/-- Helper for Chapter12 Lemma 12.1.5: once the remaining quantitative inputs are supplied in
their consumer-facing forms, the trial-pair mixed-order bound and the eventual full-step
sufficient-decrease statement follow by direct transport. -/
private lemma mixedOrderSourceDenominator_tendsto_zero_of_boundedMultiplier
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hMultiplierBounded :
      ∃ R : ℝ, 0 ≤ R ∧
        ∀ᶠ k in atTop, ‖method.multiplier k - lambdaStar‖ ≤ R) :
    Tendsto
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖))
      atTop
      (nhds 0) := by
  rcases hMultiplierBounded with ⟨R, hR_nonneg, hMultiplierTail⟩
  have hIterateErrorTendsto :
      Tendsto (fun k ↦ ‖method.iterate k - xStar‖) atTop (nhds 0) := by
    -- Rewrite primal convergence to the root as convergence of the primal error norm to `0`.
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hIterateTendsto)
  have hIterateErrorLeOne :
      ∀ᶠ k in atTop, ‖method.iterate k - xStar‖ ≤ 1 := by
    have hIterateErrorLtOne :
        ∀ᶠ k in atTop, ‖method.iterate k - xStar‖ < 1 := by
      -- The real-valued primal error norm eventually lies in any right neighborhood of `0`.
      exact (tendsto_order.1 hIterateErrorTendsto).2 1 zero_lt_one
    filter_upwards [hIterateErrorLtOne] with k hk
    exact le_of_lt hk
  have hDenominatorBigO :
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) =O[atTop]
        (fun k ↦ ‖method.iterate k - xStar‖) := by
    refine Asymptotics.IsBigO.of_bound (R + 1) ?_
    filter_upwards [hMultiplierTail, hIterateErrorLeOne] with k hkMultiplier hkIterate
    have hkBound :
        ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖) ≤
          (R + 1) * ‖method.iterate k - xStar‖ := by
      -- Bound the parenthesized factor by `R + 1` once the primal error is `≤ 1`.
      nlinarith [hkMultiplier, hkIterate, hR_nonneg, norm_nonneg (method.iterate k - xStar)]
    have hkLeftNonneg :
        0 ≤ ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) := by
      positivity
    have hkRightNonneg :
        0 ≤ (R + 1) * ‖method.iterate k - xStar‖ := by
      nlinarith [hR_nonneg, norm_nonneg (method.iterate k - xStar)]
    have hkFactorNonneg :
        0 ≤ ‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖ := by
      positivity
    simpa [Real.norm_eq_abs, abs_of_nonneg hkLeftNonneg, abs_of_nonneg hkRightNonneg,
      abs_of_nonneg hkFactorNonneg] using
      hkBound
  -- Compose the mixed-order denominator bound with the primal error convergence to `0`.
  exact hDenominatorBigO.trans_tendsto hIterateErrorTendsto

/-- Helper for Chapter12 Lemma 12.1.5: the product max norm of a primal-dual pair is bounded by
the `WithLp 2` norm of the same pair. This is the cheap lower comparison used when transporting
regular-zero bounds from the signed-residual owner to the merit owner. -/
private lemma prodNorm_le_withLpNorm
    (z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :
    ‖z‖ ≤ ‖WithLp.toLp 2 z‖ := by
  -- Bound both coordinates by the `WithLp` norm, then repackage them through the product max
  -- norm.
  rw [Prod.norm_def]
  refine max_le_iff.mpr ?_
  constructor
  · simpa using
      (WithLp.norm_fst_le (LagrangeNewtonPoint n) (WithLp.toLp 2 z))
  · simpa using
      (WithLp.norm_snd_le (LagrangeNewtonPoint n) (WithLp.toLp 2 z))

/-- Helper for Chapter12 Lemma 12.1.5: the `WithLp 2` norm of a primal-dual pair is at most
twice the product max norm. This is the cheap upper comparison used when squaring trial-residual
bounds back into the merit owner. -/
private lemma withLpNorm_le_two_mul_prodNorm
    (z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) :
    ‖WithLp.toLp 2 z‖ ≤ 2 * ‖z‖ := by
  -- Split the `WithLp` norm across the two coordinates and bound each coordinate by the product
  -- max norm.
  calc
    ‖WithLp.toLp 2 z‖
        ≤ ‖WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m))‖ +
            ‖WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2)‖ := by
            have hPairDecomp :
                z = (z.1, (0 : LagrangeNewtonMultiplier m)) +
                  ((0 : LagrangeNewtonPoint n), z.2) := by
              ext <;> simp
            have hSplit :
                WithLp.toLp 2 z =
                  WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m)) +
                    WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2) := by
              calc
                WithLp.toLp 2 z
                    = WithLp.toLp 2
                        ((z.1, (0 : LagrangeNewtonMultiplier m)) +
                          ((0 : LagrangeNewtonPoint n), z.2)) := by
                            exact congrArg (WithLp.toLp 2) hPairDecomp
                _ =
                    WithLp.toLp 2 (z.1, (0 : LagrangeNewtonMultiplier m)) +
                      WithLp.toLp 2 ((0 : LagrangeNewtonPoint n), z.2) := by
                        rw [WithLp.toLp_add]
            rw [hSplit]
            exact norm_add_le _ _
    _ = ‖z.1‖ + ‖z.2‖ := by
          simp
    _ ≤ 2 * ‖z‖ := by
          rw [Prod.norm_def]
          nlinarith [le_max_left ‖z.1‖ ‖z.2‖, le_max_right ‖z.1‖ ‖z.2‖]

/-- Helper for Chapter12 Lemma 12.1.5: the mixed-order source denominator is pointwise bounded
by the square of the current primal-dual pair norm, up to a fixed factor. This is the stable
bridge from the source scalar owner to the Chapter 3 regular-zero pair owner. -/
private lemma mixedOrderSourceDenominator_isBigO_pairErrorSq :
    (fun k ↦
      ‖method.iterate k - xStar‖ *
        (‖method.iterate k - xStar‖ +
          ‖method.multiplier k - lambdaStar‖)) =O[atTop]
      (fun k ↦
        ‖WithLp.toLp 2
            (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ^ (2 : ℕ)) := by
  refine Asymptotics.IsBigO.of_bound 2 <| Filter.Eventually.of_forall fun k ↦ ?_
  let xErr : LagrangeNewtonPoint n := method.iterate k - xStar
  let lamErr : LagrangeNewtonMultiplier m := method.multiplier k - lambdaStar
  let pairErr : ℝ := ‖WithLp.toLp 2 (xErr, lamErr)‖
  have hxErrLe : ‖xErr‖ ≤ pairErr := by
    simpa [pairErr] using
      (WithLp.norm_fst_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (xErr, lamErr)))
  have hLamErrLe : ‖lamErr‖ ≤ pairErr := by
    simpa [pairErr] using
      (WithLp.norm_snd_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (xErr, lamErr)))
  have hkBound :
      ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) ≤
        2 * pairErr ^ (2 : ℕ) := by
    calc
      ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖)
          = ‖xErr‖ * (‖xErr‖ + ‖lamErr‖) := by
              simp [xErr, lamErr]
      _ ≤ pairErr * (2 * pairErr) := by
            nlinarith [hxErrLe, hLamErrLe, norm_nonneg xErr, norm_nonneg lamErr,
              norm_nonneg (WithLp.toLp 2 (xErr, lamErr))]
      _ = 2 * pairErr ^ (2 : ℕ) := by
            rw [pow_two]
            ring
  have hkLeftNonneg :
      0 ≤ ‖method.iterate k - xStar‖ *
        (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) := by
    positivity
  have hkFactorNonneg :
      0 ≤ ‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖ := by
    positivity
  have hkRightNonneg : 0 ≤ 2 * pairErr ^ (2 : ℕ) := by
    positivity
  simpa [pairErr, Real.norm_eq_abs, abs_of_nonneg hkLeftNonneg, abs_of_nonneg hkFactorNonneg,
    abs_of_nonneg hkRightNonneg]
    using hkBound

/-- Helper for Chapter12 Lemma 12.1.5: once the full-step trial-pair error satisfies the
mixed-order source bound and the multiplier tail is bounded, the full-step trial pair converges
to `(xStar, lambdaStar)`. -/
private lemma trialPairTail_tendstoRoot_of_mixedOrderBound
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hMultiplierBounded :
      ∃ R : ℝ, 0 ≤ R ∧
        ∀ᶠ k in atTop, ‖method.multiplier k - lambdaStar‖ ≤ R)
    (hTrialPair :
      (fun k ↦
        ‖WithLp.toLp 2
            (method.iterate k + method.pointDirection k - xStar,
              method.multiplier k + method.multiplierDirection k - lambdaStar)‖) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖))) :
    Tendsto
      (fun k ↦
        (method.iterate k + method.pointDirection k,
          method.multiplier k + method.multiplierDirection k))
      atTop
      (nhds (xStar, lambdaStar)) := by
  let trialPointError : ℕ → LagrangeNewtonPoint n :=
    fun k ↦ method.iterate k + method.pointDirection k - xStar
  let trialMultiplierError : ℕ → LagrangeNewtonMultiplier m :=
    fun k ↦ method.multiplier k + method.multiplierDirection k - lambdaStar
  let trialPairNorm : ℕ → ℝ :=
    fun k ↦ ‖WithLp.toLp 2 (trialPointError k, trialMultiplierError k)‖
  have hDenominatorZero :
      Tendsto
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖))
        atTop
        (nhds 0) :=
    mixedOrderSourceDenominator_tendsto_zero_of_boundedMultiplier
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hMultiplierBounded
  have hTrialPairNormZero :
      Tendsto trialPairNorm atTop (nhds 0) := by
    -- The mixed-order trial-pair estimate collapses to norm convergence once the source
    -- denominator is known to vanish.
    simpa [trialPairNorm] using hTrialPair.trans_tendsto hDenominatorZero
  have hTrialPointErrorBigO :
      (fun k ↦ ‖trialPointError k‖) =O[atTop] trialPairNorm := by
    -- Project the full-step pair error to the primal coordinate using the canonical `L²`
    -- component bound.
    refine Asymptotics.IsBigO.of_bound 1 <|
      Filter.Eventually.of_forall fun k ↦ ?_
    have hk :
        ‖trialPointError k‖ ≤ trialPairNorm k := by
      simpa [trialPointError, trialMultiplierError, trialPairNorm] using
        (WithLp.norm_fst_le (LagrangeNewtonPoint n)
          (WithLp.toLp 2 (trialPointError k, trialMultiplierError k)))
    simpa [trialPairNorm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)] using hk
  have hTrialMultiplierErrorBigO :
      (fun k ↦ ‖trialMultiplierError k‖) =O[atTop] trialPairNorm := by
    -- Repeat the same coordinate projection for the multiplier error.
    refine Asymptotics.IsBigO.of_bound 1 <|
      Filter.Eventually.of_forall fun k ↦ ?_
    have hk :
        ‖trialMultiplierError k‖ ≤ trialPairNorm k := by
      simpa [trialPointError, trialMultiplierError, trialPairNorm] using
        (WithLp.norm_snd_le (LagrangeNewtonPoint n)
          (WithLp.toLp 2 (trialPointError k, trialMultiplierError k)))
    simpa [trialPairNorm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)] using hk
  have hTrialPointErrorZero :
      Tendsto (fun k ↦ ‖trialPointError k‖) atTop (nhds 0) :=
    hTrialPointErrorBigO.trans_tendsto hTrialPairNormZero
  have hTrialMultiplierErrorZero :
      Tendsto (fun k ↦ ‖trialMultiplierError k‖) atTop (nhds 0) :=
    hTrialMultiplierErrorBigO.trans_tendsto hTrialPairNormZero
  have hTrialPointTendsto :
      Tendsto (fun k ↦ method.iterate k + method.pointDirection k) atTop (nhds xStar) := by
    -- Rewrite the primal full-step tail through the vanishing primal error norm.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [trialPointError, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hTrialPointErrorZero
  have hTrialMultiplierTendsto :
      Tendsto
        (fun k ↦ method.multiplier k + method.multiplierDirection k)
        atTop
        (nhds lambdaStar) := by
    -- Rewrite the multiplier full-step tail through the vanishing multiplier error norm.
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [trialMultiplierError, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
      hTrialMultiplierErrorZero
  -- Pair the primal and multiplier convergence statements to recover convergence of the full-step
  -- trial pair to the root.
  simpa [nhds_prod_eq] using hTrialPointTendsto.prodMk_nhds hTrialMultiplierTendsto

/-- A vanishing subsequence of full trial merits forces all merits to vanish. -/
private lemma currentMerit_tendsto_zero_of_trialMeritZero {χ : ℕ → ℕ}
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hTrialMeritZero :
      Tendsto
        (fun k : ℕ ↦
          lagrangeNewtonMeritFunction
            problem
            (method.iterate (χ k + 1) + method.pointDirection (χ k + 1))
            (method.multiplier (χ k + 1) + method.multiplierDirection (χ k + 1)))
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
      atTop
      (nhds 0) := by
  let shiftedMerit : ℕ → ℝ :=
    fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))
  let trialMerit : ℕ → ℝ :=
    fun k : ℕ ↦
      lagrangeNewtonMeritFunction
        problem
        (method.iterate k + method.pointDirection k)
        (method.multiplier k + method.multiplierDirection k)
  have hShiftedAntitone : Antitone shiftedMerit :=
    stageMerit_antitone_of_noTermination
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hNoTermination
  have hShiftedNonneg : ∀ k : ℕ, 0 ≤ shiftedMerit k := by
    intro k
    -- Each recorded merit is a squared residual norm.
    dsimp [shiftedMerit]
    rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq]
    positivity
  by_contra hCurrentMeritNotZero
  have hShiftedNotZero :
      ¬ Tendsto shiftedMerit atTop (nhds 0) := by
    intro hShiftedZero
    exact hCurrentMeritNotZero <|
      currentMerit_tendsto_zero_of_shiftedStageMerit
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hShiftedZero
  have hUpperFails : ¬ ∀ b > 0, ∀ᶠ k in atTop, shiftedMerit k < b := by
    intro hUpper
    refine hShiftedNotZero <| tendsto_order.2 ?_
    constructor
    · intro a ha
      -- Nonnegativity of the stage merit gives the lower-order half of convergence to `0`.
      filter_upwards with k
      linarith [hShiftedNonneg k]
    · intro b hb
      exact hUpper b hb
  have hUpperFailure :
      ∃ ε > 0, ¬ ∀ᶠ k in atTop, shiftedMerit k < ε := by
    by_contra hNoFailure
    push_neg at hNoFailure
    exact hUpperFails hNoFailure
  rcases hUpperFailure with ⟨ε, hε_pos, hNotEventuallyLt⟩
  have hShiftedLowerBound : ∀ k : ℕ, ε ≤ shiftedMerit k := by
    intro k
    by_contra hk
    have hkLt : shiftedMerit k < ε := by
      linarith
    have hEventuallyLt :
        ∀ᶠ j in atTop, shiftedMerit j < ε := by
      filter_upwards [eventually_ge_atTop k] with j hj
      exact lt_of_le_of_lt (hShiftedAntitone hj) hkLt
    exact hNotEventuallyLt hEventuallyLt
  -- A single sufficiently good trial would be accepted with unit length
  -- and contradict the lower bound on all subsequent merits.
  have hβ : 0 < 1 - method.beta := sub_pos.mpr method.beta_mem.2
  obtain ⟨i, hi⟩ := ((tendsto_order.1 hTrialMeritZero).2
    ((1 - method.beta) * ε) (mul_pos hβ hε_pos)).exists
  let k := χ i + 1
  have hk : 1 ≤ k := by omega
  have hsmall : trialMerit k < (1 - method.beta) * ε := hi
  have hDecrease :
      lagrangeNewtonSufficientDecrease method.meritFunction method.beta
        (method.iterate k) (method.multiplier k)
        (method.pointDirection k) (method.multiplierDirection k) 1 := by
    rw [lagrangeNewtonSufficientDecrease_iff]
    have ht : trialMerit k ≤ (1 - method.beta) *
        method.meritFunction (method.iterate k) (method.multiplier k) :=
      hsmall.le.trans (mul_le_mul_of_nonneg_left (hShiftedLowerBound (χ i)) hβ.le)
    simpa [trialMerit, hMethod.meritFunction_eq, lagrangeNewtonTrialPoint_eq,
      lagrangeNewtonTrialMultiplier_eq] using ht
  have hs : method.stepSizeAt k = 1 := by
    by_cases hz : method.quarteringCount k = 0
    · rw [LagrangeNewtonMethod.stepSizeAt_eq, hz, lagrangeNewtonStepSize_eq]
      norm_num
    · have hrej := method.minimal_quarteringCount hk (hNoTermination k hk)
        (Nat.pos_iff_ne_zero.mpr hz)
      exact (hrej (by simpa [lagrangeNewtonStepSize_eq] using hDecrease)).elim
  have hsucc := primalDualIterateSucc_eq_addDirections_of_stepSizeEqOne
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
    hk (hNoTermination k hk) hs
  have heq : shiftedMerit k = trialMerit k := by
    simpa [shiftedMerit, trialMerit, hMethod.meritFunction_eq,
      LagrangeNewtonMethod.primalDualIterate_eq] using congrArg
        (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
          lagrangeNewtonMeritFunction problem z.1 z.2) hsucc
  have hfloor := hShiftedLowerBound k
  rw [heq] at hfloor
  nlinarith [method.beta_mem.1]

/-- Helper for Chapter12 Lemma 12.1.5: once the current-owner merit tends to `0`, the actual
primal-dual error controls the current merit from below by a fixed quadratic factor on a tail.
This is the regular-zero lower comparison later used in the `α = 1` sufficient-decrease
estimate. -/
private lemma eventuallyCurrentMerit_ge_pairErrorSq_of_currentMeritZero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hCurrentMeritZero :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
        atTop
        (nhds 0)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ k in atTop,
        c *
            ‖WithLp.toLp 2
                (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ^ (2 : ℕ) ≤
          method.meritFunction (method.iterate k) (method.multiplier k) := by
  let F :=
    signedLagrangeNewtonResidualState problem
  let A := fderiv ℝ F (xStar, lambdaStar)
  let β : ℝ := ‖A.inverse‖
  let α : ℝ := max (‖A‖ + 1 / (2 * β)) (2 * β)
  let μ : ℝ := max ‖A‖ ‖A.inverse‖
  have hActualPairTendsto :
      Tendsto method.primalDualIterate atTop (nhds (xStar, lambdaStar)) :=
    actualPair_tendsto_root_of_currentMeritZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hCurrentMeritZero
  have hRegular :
      IsRegularZero F (xStar, lambdaStar) :=
    signedResidualState_isRegularZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  by_cases hμ : μ = 0
  · refine ⟨1, zero_lt_one, Filter.Eventually.of_forall ?_⟩
    intro k
    have hkProdZero :
        ‖method.primalDualIterate k - (xStar, lambdaStar)‖ = 0 := by
      have hAinv : A.IsInvertible := hRegular.2.2
      have hA_norm : ‖A‖ = 0 := by
        have hA_le : ‖A‖ ≤ μ := by
          dsimp [μ]
          exact le_max_left ‖A‖ ‖A.inverse‖
        rw [hμ] at hA_le
        exact le_antisymm hA_le (norm_nonneg _)
      have hA_zero : A = 0 := norm_eq_zero.mp hA_norm
      have hkVecZero :
          method.primalDualIterate k - (xStar, lambdaStar) = 0 := by
        calc
          method.primalDualIterate k - (xStar, lambdaStar) =
              A.inverse (A (method.primalDualIterate k - (xStar, lambdaStar))) := by
                rw [hAinv.inverse_apply_self]
          _ = 0 := by simp [hA_zero]
      simpa [hkVecZero]
    have hkPairNormLe :
        ‖WithLp.toLp 2
            (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ≤
          2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := by
      simpa [LagrangeNewtonMethod.primalDualIterate_eq, sub_eq_add_neg] using
        withLpNorm_le_two_mul_prodNorm
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
          (method.primalDualIterate k - (xStar, lambdaStar))
    have hkPairZero :
        ‖WithLp.toLp 2
            (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ = 0 := by
      have hkLeZero :
          ‖WithLp.toLp 2
              (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ≤ 0 := by
        calc
          ‖WithLp.toLp 2
              (method.iterate k - xStar, method.multiplier k - lambdaStar)‖
              ≤ 2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := hkPairNormLe
          _ = 0 := by simp [hkProdZero]
      exact le_antisymm hkLeZero (norm_nonneg _)
    have hkMeritNonneg :
        0 ≤ method.meritFunction (method.iterate k) (method.multiplier k) := by
      rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq]
      positivity
    simpa [hkPairZero] using hkMeritNonneg
  · have hμ_nonneg : 0 ≤ μ := by
      dsimp [μ]
      exact le_trans (norm_nonneg A) (le_max_left ‖A‖ ‖A.inverse‖)
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ_nonneg (Ne.symm hμ)
    have hα_lefthand : ‖A‖ ≤ α := by
      have hterm_nonneg : 0 ≤ 1 / (2 * β) := by positivity
      calc
        ‖A‖ ≤ ‖A‖ + 1 / (2 * β) := by linarith
        _ ≤ α := le_max_left _ _
    have hα_righthand : ‖A.inverse‖ ≤ α := by
      have hAinvTwo : ‖A.inverse‖ ≤ 2 * β := by
        dsimp [β]
        nlinarith [norm_nonneg A.inverse]
      calc
        ‖A.inverse‖ ≤ 2 * β := hAinvTwo
        _ ≤ α := le_max_right _ _
    have hμ_le_α : μ ≤ α := by
      simpa [μ] using max_le hα_lefthand hα_righthand
    have hAlphaPos : 0 < α := lt_of_lt_of_le hμ_pos hμ_le_α
    have hComparison :
        ∀ᶠ k in atTop,
          (1 / α) * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ ≤
              ‖F (method.primalDualIterate k)‖ ∧
            ‖F (method.primalDualIterate k)‖ ≤
              α * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := by
      rcases
          (show
              ∃ δ > 0,
                ∀ ⦃y : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m⦄,
                  ‖y - (xStar, lambdaStar)‖ < δ →
                    (1 / α) * ‖y - (xStar, lambdaStar)‖ ≤ ‖F y‖ ∧
                      ‖F y‖ ≤ α * ‖y - (xStar, lambdaStar)‖ by
            simpa [F, A, β, α] using
              norm_image_bounds_near_root_of_invertible_fderiv
                F
                (xStar, lambdaStar)
                hRegular) with
        ⟨δ, hδ_pos, hδbound⟩
      have hActualBall :
          ∀ᶠ k in atTop,
            method.primalDualIterate k ∈ Metric.ball (xStar, lambdaStar) δ :=
        hActualPairTendsto.eventually (Metric.ball_mem_nhds (xStar, lambdaStar) hδ_pos)
      filter_upwards [hActualBall] with k hkBall
      have hkNorm :
          ‖method.primalDualIterate k - (xStar, lambdaStar)‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hkBall
      exact hδbound hkNorm
    let c : ℝ := (1 / (2 * α)) ^ (2 : ℕ)
    refine ⟨c, by positivity, ?_⟩
    filter_upwards [hComparison] with k hk
    have hkPairNormLe :
        ‖WithLp.toLp 2
            (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ≤
          2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := by
      simpa [LagrangeNewtonMethod.primalDualIterate_eq, sub_eq_add_neg] using
        withLpNorm_le_two_mul_prodNorm
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
          (method.primalDualIterate k - (xStar, lambdaStar))
    have hkResidualProdEq :
        ‖signedLagrangeNewtonResidualState problem (method.primalDualIterate k)‖ =
          ‖lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k)‖ := by
      rw [LagrangeNewtonMethod.primalDualIterate_eq, signedLagrangeNewtonResidualState,
        signedLagrangeNewtonResidual, Prod.norm_def, Prod.norm_def]
      simp [norm_neg]
    have hkResidualProdLe :
        ‖F (method.primalDualIterate k)‖ ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ := by
      calc
        ‖F (method.primalDualIterate k)‖
            = ‖lagrangeNewtonRootResidual problem (method.iterate k) (method.multiplier k)‖ := by
                simpa [F] using hkResidualProdEq
        _ ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ := by
                exact
                  prodNorm_le_withLpNorm
                    method xStar lambdaStar problem hMethod hObjectiveContDiffOn
                    hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
                    hSecondOrderSufficient
                    (lagrangeNewtonRootResidual problem
                      (method.iterate k)
                      (method.multiplier k))
    have hkResidualLower :
        (1 / (2 * α)) *
            ‖WithLp.toLp
                2
                (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ := by
      have hkScaledPair :
          (1 / (2 * α)) *
              ‖WithLp.toLp
                  2
                  (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ≤
            (1 / α) * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := by
        have hScaleNonneg : 0 ≤ 1 / (2 * α) := by positivity
        have hkScaled :=
          mul_le_mul_of_nonneg_left hkPairNormLe hScaleNonneg
        have hReassoc :
            (1 / (2 * α)) * (2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖) =
              (1 / α) * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := by
          field_simp [hAlphaPos.ne']
        calc
          (1 / (2 * α)) *
              ‖WithLp.toLp
                  2
                  (method.iterate k - xStar, method.multiplier k - lambdaStar)‖
              ≤
            (1 / (2 * α)) * (2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖) :=
                hkScaled
          _ = (1 / α) * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := hReassoc
      exact hkScaledPair.trans (hk.1.trans hkResidualProdLe)
    have hkLeftNonneg :
        0 ≤
          (1 / (2 * α)) *
            ‖WithLp.toLp
                2
                (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ := by
      positivity
    have hkRightNonneg :
        0 ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ := by
      positivity
    have hkSq :
        ((1 / (2 * α)) *
            ‖WithLp.toLp
                2
                (method.iterate k - xStar, method.multiplier k - lambdaStar)‖) ^ (2 : ℕ) ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ ^ (2 : ℕ) :=
      (sq_le_sq₀ hkLeftNonneg hkRightNonneg).2 hkResidualLower
    have hkSq' :
        c *
            ‖WithLp.toLp
                2
                (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ^ (2 : ℕ) ≤
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ ^ (2 : ℕ) := by
      let pairNorm :=
        ‖WithLp.toLp
            2
            (method.iterate k - xStar, method.multiplier k - lambdaStar)‖
      have hPairSq :
          ((1 / (2 * α)) * pairNorm) ^ (2 : ℕ) = c * pairNorm ^ (2 : ℕ) := by
        -- Normalize the scalar square in one isolated arithmetic lemma to avoid a large
        -- `simp` search on the main inequality.
        dsimp [c, pairNorm]
        ring
      have hkSqPairNorm :
          ((1 / (2 * α)) * pairNorm) ^ (2 : ℕ) ≤
            ‖WithLp.toLp 2
                (lagrangeNewtonRootResidual problem
                  (method.iterate k)
                  (method.multiplier k))‖ ^ (2 : ℕ) := by
        simpa [pairNorm] using hkSq
      -- Rewrite only the scalar coefficient before comparing with the merit owner.
      calc
        c * pairNorm ^ (2 : ℕ) = ((1 / (2 * α)) * pairNorm) ^ (2 : ℕ) := by
          exact hPairSq.symm
        _ ≤
            ‖WithLp.toLp 2
                (lagrangeNewtonRootResidual problem
                  (method.iterate k)
                  (method.multiplier k))‖ ^ (2 : ℕ) := hkSqPairNorm
    have hkMeritEq :
        method.meritFunction (method.iterate k) (method.multiplier k) =
          ‖WithLp.toLp 2
              (lagrangeNewtonRootResidual problem
                (method.iterate k)
                (method.multiplier k))‖ ^ (2 : ℕ) := by
      -- Keep the merit owner in its packaged residual-norm form without reopening a broad
      -- simplifier search at the final step.
      rw [hMethod.meritFunction_eq, lagrangeNewtonMeritFunction_eq]
    calc
      c *
          ‖WithLp.toLp
              2
              (method.iterate k - xStar, method.multiplier k - lambdaStar)‖ ^ (2 : ℕ) ≤
        ‖WithLp.toLp 2
            (lagrangeNewtonRootResidual problem
              (method.iterate k)
              (method.multiplier k))‖ ^ (2 : ℕ) := hkSq'
      _ = method.meritFunction (method.iterate k) (method.multiplier k) := hkMeritEq.symm

/-- Helper for Chapter12 Lemma 12.1.5: the live-minus-frozen Lagrangian Hessian action is exactly
the weighted constraint-Hessian sum driven by `lambdaStar - lam`. -/
private lemma liveMinusFrozenLagrangianHessianAction_eq_constraintHessianSum
    {x : LagrangeNewtonPoint n}
    {lam : LagrangeNewtonMultiplier m}
    {d : LagrangeNewtonPoint n}
    (hObjectiveC2 : ContDiffAt ℝ 2 problem.objective x)
    (hConstraintC2 : ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x) :
    Matrix.toEuclideanLin
        (hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x -
          hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x)
        d =
      ∑ i : Fin m, (lambdaStar i - lam i) •
        Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d := by
  let W := hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x
  let W0 := hessianMatrixAt (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lambdaStar) x
  have hLive :
      Matrix.toEuclideanLin W d =
        Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
          ∑ i : Fin m, lam i • Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d :=
    lagrangianHessianAction_eq_of_contDiffAt
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      (x := x)
      (lam := lam)
      (d := d)
      hObjectiveC2
      hConstraintC2
  have hFrozen :
      Matrix.toEuclideanLin W0 d =
        Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
          ∑ i : Fin m, lambdaStar i •
            Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d :=
    lagrangianHessianAction_eq_of_contDiffAt
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      (x := x)
      (lam := lambdaStar)
      (d := d)
      hObjectiveC2
      hConstraintC2
  have hDiffEq :
      Matrix.toEuclideanLin (W - W0) d =
        Matrix.toEuclideanLin W d - Matrix.toEuclideanLin W0 d := by
    have hSplit :=
      matrixToEuclideanLin_sub_split problem
        W
        W0
        d
    exact (sub_eq_iff_eq_add'.2 hSplit).symm
  have hCoeffCollapse :
      Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
            ∑ i : Fin m, lam i • Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d -
          (Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
            ∑ i : Fin m, lambdaStar i •
              Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d) =
        ∑ i : Fin m, (lambdaStar i - lam i) •
          Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d := by
    let v : Fin m → LagrangeNewtonPoint n :=
      fun i ↦ Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d
    -- Cancel the common objective-Hessian term first, then collapse the coefficient difference
    -- into a pointwise `sub_smul` identity under the finite sum.
    calc
      Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d - ∑ i : Fin m, lam i • v i -
            (Matrix.toEuclideanLin (hessianMatrixAt problem.objective x) d -
              ∑ i : Fin m, lambdaStar i • v i) =
          ∑ i : Fin m, lambdaStar i • v i - ∑ i : Fin m, lam i • v i := by
            abel
      _ = ∑ i : Fin m, (lambdaStar i • v i - lam i • v i) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ i : Fin m, (lambdaStar i - lam i) • v i := by
            refine Finset.sum_congr rfl ?_
            intro i _
            exact (sub_smul (lambdaStar i) (lam i) (v i)).symm
      _ = ∑ i : Fin m, (lambdaStar i - lam i) •
            Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d := by
            simp [v]
  -- Normalize the two Hessian actions once, then collapse the coefficient difference
  -- coordinatewise.
  calc
    Matrix.toEuclideanLin (W - W0) d = Matrix.toEuclideanLin W d - Matrix.toEuclideanLin W0 d :=
      hDiffEq
    _ =
      ∑ i : Fin m, (lambdaStar i - lam i) •
        Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d := by
          rw [hLive, hFrozen, hCoeffCollapse]

private lemma liveLambdaHessianCorrection_isBigO_mixedOrderSource
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦
      let x := method.iterate k
      let lam := method.multiplier k
      let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
      let W0 := hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) x
      ‖Matrix.toEuclideanLin (W - W0) (x - xStar)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  classical
  let correctionTerm : Fin m → ℕ → ℝ :=
    fun i k ↦
      let x := method.iterate k
      ‖lambdaStar i - method.multiplier k i‖ *
        ‖Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) (x - xStar)‖
  let termConst : Fin m → ℝ :=
    fun i ↦ ((n : ℝ) ^ (2 : ℕ)) * (‖hessianMatrixAt (problem.constraint i) xStar‖ + 1)
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hObjectiveBallC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hEventuallyObjective :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rObjective :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrObjective)
  have hEventuallyConstraint :
      ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rConstraint :=
    hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrConstraint)
  have hEachMatrixBound :
      ∀ i : Fin m,
        ∀ᶠ k in atTop,
          ‖hessianMatrixAt (problem.constraint i) (method.iterate k)‖ ≤
            ‖hessianMatrixAt (problem.constraint i) xStar‖ + 1 := by
    intro i
    have hConstraintC2AtRoot :
        ContDiffAt ℝ 2 (problem.constraint i) xStar :=
      (constraintContDiffAt_of_constraintVectorContDiffOnNhds
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient i).of_le (by norm_num)
    have hHessianCont :
        ContinuousAt (fun x : LagrangeNewtonPoint n ↦ hessianMatrixAt (problem.constraint i) x) xStar :=
      hessianMatrixAt_continuousAt_of_contDiffAt
        (problem := problem)
        (x := xStar)
        hConstraintC2AtRoot
    have hEventuallyClose :
        ∀ᶠ k in atTop,
          ‖hessianMatrixAt (problem.constraint i) (method.iterate k) -
              hessianMatrixAt (problem.constraint i) xStar‖ < 1 := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        (hHessianCont.tendsto.comp hIterateTendsto).eventually
          (Metric.ball_mem_nhds (hessianMatrixAt (problem.constraint i) xStar) zero_lt_one)
    filter_upwards [hEventuallyClose] with k hk
    have hkLe :
        ‖hessianMatrixAt (problem.constraint i) (method.iterate k) -
            hessianMatrixAt (problem.constraint i) xStar‖ ≤ 1 := le_of_lt hk
    calc
      ‖hessianMatrixAt (problem.constraint i) (method.iterate k)‖
          ≤
        ‖hessianMatrixAt (problem.constraint i) (method.iterate k) -
            hessianMatrixAt (problem.constraint i) xStar‖ +
          ‖hessianMatrixAt (problem.constraint i) xStar‖ := by
            simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
              (norm_add_le
                (hessianMatrixAt (problem.constraint i) (method.iterate k) -
                  hessianMatrixAt (problem.constraint i) xStar)
                (hessianMatrixAt (problem.constraint i) xStar))
      _ ≤ ‖hessianMatrixAt (problem.constraint i) xStar‖ + 1 := by
            linarith
  have hAllMatrixBound :
      ∀ᶠ k in atTop,
        ∀ i : Fin m,
          ‖hessianMatrixAt (problem.constraint i) (method.iterate k)‖ ≤
            ‖hessianMatrixAt (problem.constraint i) xStar‖ + 1 := by
    have hFinite :
        ∀ s : Finset (Fin m),
          ∀ᶠ k in atTop,
            ∀ i ∈ s,
              ‖hessianMatrixAt (problem.constraint i) (method.iterate k)‖ ≤
                ‖hessianMatrixAt (problem.constraint i) xStar‖ + 1 := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · exact Filter.Eventually.of_forall fun _ _ hi ↦ by cases hi
      · intro a s ha hs
        filter_upwards [hEachMatrixBound a, hs] with k hkA hkS
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hiS
        · exact hkA
        · exact hkS i hiS
    filter_upwards [hFinite Finset.univ] with k hk i
    exact hk i (Finset.mem_univ i)
  let totalConst : ℝ := ∑ i : Fin m, termConst i
  refine Asymptotics.IsBigO.of_bound totalConst ?_
  filter_upwards [hEventuallyObjective, hEventuallyConstraint, hAllMatrixBound] with k
      hkObjective hkConstraint hkMatrix
  let x : LagrangeNewtonPoint n := method.iterate k
  let lam : LagrangeNewtonMultiplier m := method.multiplier k
  let d : LagrangeNewtonPoint n := x - xStar
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let W0 := hessianMatrixAt (fun y ↦ problem.lagrangian y lambdaStar) x
  have hObjectiveC2 :
      ContDiffAt ℝ 2 problem.objective x := by
    exact (hObjectiveBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkObjective)).of_le (by norm_num)
  have hConstraintVectorC3 :
      ContDiffAt ℝ 3 problem.constraintVector x :=
    hConstraintBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkConstraint)
  have hConstraintC2 :
      ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
    intro i
    exact
      (constraintContDiffAt_of_constraintVectorContDiffAt
        (method := method)
        (xStar := xStar)
        (lambdaStar := lambdaStar)
        (problem := problem)
        (hMethod := hMethod)
        (hObjectiveContDiffOn := hObjectiveContDiffOn')
        (hConstraintContDiffOn := hConstraintContDiffOn')
        (hSourceIterateTendsto := hSourceIterateTendsto)
        (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient)
        (x := x)
        (hVectorContDiffAt := hConstraintVectorC3)
        i).of_le (by norm_num)
  have hCorrectionEq :
      Matrix.toEuclideanLin (W - W0) d =
        ∑ i : Fin m, (lambdaStar i - lam i) •
          Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d :=
    liveMinusFrozenLagrangianHessianAction_eq_constraintHessianSum
      (method := method)
      (xStar := xStar)
      (lambdaStar := lambdaStar)
      (problem := problem)
      (hMethod := hMethod)
      (hObjectiveContDiffOn := hObjectiveContDiffOn')
      (hConstraintContDiffOn := hConstraintContDiffOn')
      (hSourceIterateTendsto := hSourceIterateTendsto)
      (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient)
      (x := x)
      (lam := lam)
      (d := d)
      hObjectiveC2
      hConstraintC2
  have hTermBound :
      ∀ i : Fin m,
        correctionTerm i k ≤
          termConst i *
            (‖method.iterate k - xStar‖ *
              (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖)) := by
    intro i
    have hActionBound :
        ‖Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d‖ ≤
          termConst i * ‖method.iterate k - xStar‖ := by
      calc
        ‖Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d‖
            ≤ ((n : ℝ) ^ (2 : ℕ)) * ‖hessianMatrixAt (problem.constraint i) x‖ * ‖d‖ := by
                exact
                  matrixToEuclideanLin_norm_le_entrywiseNorm
                    (method := method)
                    (xStar := xStar)
                    (lambdaStar := lambdaStar)
                    (problem := problem)
                    (hMethod := hMethod)
                    (hObjectiveContDiffOn := hObjectiveContDiffOn')
                    (hConstraintContDiffOn := hConstraintContDiffOn')
                    (hSourceIterateTendsto := hSourceIterateTendsto)
                    (hFullColumnRank := hFullColumnRank)
                    (hSecondOrderSufficient := hSecondOrderSufficient)
                    (A := hessianMatrixAt (problem.constraint i) x)
                    (v := d)
        _ ≤ ((n : ℝ) ^ (2 : ℕ)) * (‖hessianMatrixAt (problem.constraint i) xStar‖ + 1) * ‖d‖ := by
              gcongr
              exact hkMatrix i
        _ = termConst i * ‖method.iterate k - xStar‖ := by
              simp [termConst, x, d]
    have hCoordBound :
        ‖lambdaStar i - lam i‖ ≤ ‖method.multiplier k - lambdaStar‖ := by
      have hiNorm :
          ‖(method.multiplier k - lambdaStar) i‖ ≤ ‖method.multiplier k - lambdaStar‖ := by
        simpa using (PiLp.norm_apply_le (x := method.multiplier k - lambdaStar) i)
      calc
        ‖lambdaStar i - lam i‖ = ‖-((method.multiplier k - lambdaStar) i)‖ := by
          simp [lam, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
        _ = ‖(method.multiplier k - lambdaStar) i‖ := norm_neg _
        _ ≤ ‖method.multiplier k - lambdaStar‖ := hiNorm
    have hMixedBound :
        ‖method.multiplier k - lambdaStar‖ * ‖method.iterate k - xStar‖ ≤
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖) := by
      nlinarith [norm_nonneg (method.iterate k - xStar),
        norm_nonneg (method.multiplier k - lambdaStar)]
    calc
      correctionTerm i k
          = ‖lambdaStar i - lam i‖ *
              ‖Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d‖ := by
                simp [correctionTerm, x, lam, d]
      _ ≤ ‖method.multiplier k - lambdaStar‖ * (termConst i * ‖method.iterate k - xStar‖) := by
            gcongr
      _ = termConst i * (‖method.multiplier k - lambdaStar‖ * ‖method.iterate k - xStar‖) := by
            ring
      _ ≤
        termConst i *
          (‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖)) := by
              gcongr
  have hCorrectionBound :
      ‖Matrix.toEuclideanLin (W - W0) d‖ ≤
        totalConst *
          (‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖)) := by
    calc
      ‖Matrix.toEuclideanLin (W - W0) d‖
          = ‖∑ i : Fin m,
              (lambdaStar i - lam i) •
                Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d‖ := by
                  rw [hCorrectionEq]
      _ ≤ ∑ i : Fin m,
            ‖(lambdaStar i - lam i) •
                Matrix.toEuclideanLin (hessianMatrixAt (problem.constraint i) x) d‖ := by
                  exact norm_sum_le _ _
      _ = ∑ i : Fin m, correctionTerm i k := by
            simp [correctionTerm, x, lam, d, norm_smul]
      _ ≤ ∑ i : Fin m,
            termConst i *
              (‖method.iterate k - xStar‖ *
                (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖)) := by
                  exact Finset.sum_le_sum fun i _ ↦ hTermBound i
      _ = totalConst *
          (‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖)) := by
              simpa [totalConst] using
                (Finset.sum_mul
                  (s := Finset.univ)
                  (f := termConst)
                  (a := ‖method.iterate k - xStar‖ *
                    (‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖))).symm
  -- The mixed-order source factor is nonnegative, so the owner-level normalization can remove
  -- the absolute value introduced when rewriting `‖r‖` as `|r|` on the scalar factor.
  have hErrorSumNonneg :
      0 ≤ ‖method.iterate k - xStar‖ + ‖method.multiplier k - lambdaStar‖ := by
    exact add_nonneg (norm_nonneg _) (norm_nonneg _)
  -- Keep the final normalization in the owner spelling of this lemma; the expanded difference form
  -- caused unnecessary reduction churn here.
  simpa [totalConst, x, lam, d, W, W0, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg hErrorSumNonneg]
    using hCorrectionBound

/-- Helper for Chapter12 Lemma 12.1.5: the pair-valued live lambda-Hessian correction has the
same mixed-order source bound as its upper block, because the lower block is identically zero. -/
private lemma liveLambdaHessianCorrectionPair_isBigO_mixedOrderSource
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖WithLp.toLp 2
        (liveLambdaHessianCorrectionPair method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  simpa [liveLambdaHessianCorrectionPair] using
    liveLambdaHessianCorrection_isBigO_mixedOrderSource
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto

/-- Helper for Chapter12 Lemma 12.1.5: the exact trial-pair rhs owner inherits the mixed-order
source bound from the frozen current-base slice and the live lambda-Hessian correction. -/
private lemma exactTrialPairRhsSlice_isBigO_mixedOrderSource
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦ ‖WithLp.toLp 2 (exactTrialPairRhsSlice method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  have hFrozenSliceBigO :
      (fun k ↦ ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖)) :=
    currentBaseFrozenPointSlice_isBigO_mixedOrderSource
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hCorrectionPairBigO :
      (fun k ↦ ‖WithLp.toLp 2
          (liveLambdaHessianCorrectionPair method xStar lambdaStar problem k)‖) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖)) :=
    liveLambdaHessianCorrectionPair_isBigO_mixedOrderSource
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hRhsToSplit :
      (fun k ↦ ‖WithLp.toLp 2
          (exactTrialPairRhsSlice method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦
        ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖ +
          ‖WithLp.toLp 2
              (liveLambdaHessianCorrectionPair method xStar lambdaStar problem k)‖) := by
    refine Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ ?_
    have hDecomp :=
      exactTrialPairRhs_decomposition_currentBase
        method xStar lambdaStar problem k
    have hSplitNormLe :
        ‖WithLp.toLp 2 (exactTrialPairRhsSlice method xStar lambdaStar problem k)‖ ≤
          ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖ +
            ‖WithLp.toLp 2
                (liveLambdaHessianCorrectionPair method xStar lambdaStar problem k)‖ := by
      -- Rewrite the exact rhs owner through the frozen-plus-live decomposition once, then use the
      -- triangle inequality on the transported `WithLp` pair.
      rw [hDecomp, WithLp.toLp_add]
      exact norm_add_le _ _
    have hSplitNonneg :
        0 ≤
          ‖WithLp.toLp 2 (currentBaseFrozenPointSlice method xStar lambdaStar problem k)‖ +
            ‖WithLp.toLp 2
                (liveLambdaHessianCorrectionPair method xStar lambdaStar problem k)‖ := by
      exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hSplitNonneg] using
      hSplitNormLe
  -- Keep the exact rhs owner abstract: once its norm is bounded by the split owner, the two
  -- existing mixed-order bounds close the transport immediately.
  exact hRhsToSplit.trans (hFrozenSliceBigO.add hCorrectionPairBigO)

/-- Helper for Chapter12 Lemma 12.1.5: once the current-owner merit tends to `0`, the live
Fréchet derivative of the signed residual state stays uniformly invertible on a tail along the
actual primal-dual sequence. This is the derivative-level inverse package later used to transport
the trial-pair rhs estimate without reopening the root regularity argument. -/
private lemma eventuallyLiveFDerivInverseBound_of_currentMeritZero
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hCurrentMeritZero :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
        atTop
        (nhds 0)) :
    ∃ inverseBound : ℝ,
      0 ≤ inverseBound ∧
        ∀ᶠ k in atTop,
          (fderiv ℝ (signedLagrangeNewtonResidualState problem) (method.primalDualIterate k)).IsInvertible ∧
            ‖(fderiv ℝ (signedLagrangeNewtonResidualState problem) (method.primalDualIterate k)).inverse‖ ≤
              inverseBound := by
  let F := signedLagrangeNewtonResidualState problem
  have hActualPairTendsto :
      Tendsto method.primalDualIterate atTop (nhds (xStar, lambdaStar)) :=
    actualPair_tendsto_root_of_currentMeritZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hCurrentMeritZero
  have hRegular :
      IsRegularZero F (xStar, lambdaStar) :=
    signedResidualState_isRegularZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hFContDiffAt :
      ContDiffAt ℝ 1 F (xStar, lambdaStar) :=
    regularZero_contDiffAt F (xStar, lambdaStar) hRegular
  rcases
      exists_isInvertible_fderiv_near
        F
        (xStar, lambdaStar)
        hFContDiffAt
        hRegular.2.2 with
    ⟨δ, hδ_pos, ξ, hξ_pos, hNearInverse⟩
  have hEventuallyNear :
      ∀ᶠ k in atTop,
        ‖method.primalDualIterate k - (xStar, lambdaStar)‖ < δ := by
    have hBall :
        ∀ᶠ k in atTop, method.primalDualIterate k ∈ Metric.ball (xStar, lambdaStar) δ :=
      hActualPairTendsto.eventually (Metric.ball_mem_nhds (xStar, lambdaStar) hδ_pos)
    filter_upwards [hBall] with k hk
    simpa [Metric.mem_ball, dist_eq_norm] using hk
  refine ⟨ξ, hξ_pos.le, ?_⟩
  filter_upwards [hEventuallyNear] with k hk
  exact hNearInverse hk

/-- Helper for Chapter12 Lemma 12.1.5: a tail-only inverse bound for the live signed-residual
derivative transports the mixed-order rhs estimate in
`activeStage_trialPairErrorEquationAtLambdaStar` directly to the full-step trial-pair error. This
avoids rebuilding a matrix-level inverse package when the derivative-level root regularity API is
already available. -/
private lemma trialPairNorm_isBigO_of_eventualFDerivInverseBound
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hEventuallyInverse :
      ∃ inverseBound : ℝ,
        0 ≤ inverseBound ∧
          ∀ᶠ k in atTop,
            (fderiv ℝ (signedLagrangeNewtonResidualState problem) (method.primalDualIterate k)).IsInvertible ∧
              ‖(fderiv ℝ (signedLagrangeNewtonResidualState problem) (method.primalDualIterate k)).inverse‖ ≤
                inverseBound)
    (hRhsBigO :
      (fun k ↦ ‖WithLp.toLp 2
          (exactTrialPairRhsSlice method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖))) :
    ((fun k ↦
        ‖WithLp.toLp 2
            (method.iterate k + method.pointDirection k - xStar,
              method.multiplier k + method.multiplierDirection k - lambdaStar)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖))) := by
  rcases hEventuallyInverse with ⟨inverseBound, hInverseBoundNonneg, hInverseBound⟩
  let F := signedLagrangeNewtonResidualState problem
  let trialPairPoint : ℕ → LagrangeNewtonPoint n :=
    fun k ↦ method.iterate k + method.pointDirection k - xStar
  let trialPairMultiplier : ℕ → LagrangeNewtonMultiplier m :=
    fun k ↦ method.multiplier k + method.multiplierDirection k - lambdaStar
  let rhsPair : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k ↦ exactTrialPairRhsSlice method xStar lambdaStar problem k
  have hRhsBigO' :
      (fun k ↦ ‖WithLp.toLp 2 (rhsPair k)‖) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖)) := by
    -- Rewrite the rhs owner once so the derivative-level transport uses the short local alias.
    simpa [rhsPair] using hRhsBigO
  have hActualEq :
      ∀ᶠ k in atTop, method.iterate k = (method.sourcePrimalDualIterate k).1 := by
    -- On a completely active run, the source primal sequence is the actual iterate sequence.
    filter_upwards [Filter.Eventually.of_forall fun k ↦
      sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination k]
      with k hk
    simpa [hk, LagrangeNewtonMethod.primalDualIterate_eq]
  have hIterateTendsto : Tendsto method.iterate atTop (nhds xStar) := by
    have hActualEqSymm :
        ∀ᶠ k in atTop, (fun i ↦ (method.sourcePrimalDualIterate i).1) k = method.iterate k :=
      hActualEq.mono fun _ hk ↦ hk.symm
    exact Tendsto.congr' hActualEqSymm hSourceIterateTendsto
  have hObjectiveContDiffOn' := hObjectiveContDiffOn
  have hConstraintContDiffOn' := hConstraintContDiffOn
  rcases hObjectiveContDiffOn with ⟨sObjective, hsObjectiveNhd, hsObjectiveC3⟩
  rcases Metric.mem_nhds_iff.mp hsObjectiveNhd with ⟨rObjective, hrObjective, hballObjective⟩
  rcases hConstraintContDiffOn with ⟨sConstraint, hsConstraintNhd, hsConstraintC3⟩
  rcases Metric.mem_nhds_iff.mp hsConstraintNhd with ⟨rConstraint, hrConstraint, hballConstraint⟩
  have hObjectiveBallC3 :
      ContDiffOn ℝ 3 problem.objective (Metric.ball xStar rObjective) :=
    hsObjectiveC3.mono hballObjective
  have hConstraintBallC3 :
      ContDiffOn ℝ 3 problem.constraintVector (Metric.ball xStar rConstraint) :=
    hsConstraintC3.mono hballConstraint
  have hTrialPairVsRhs :
      (fun k ↦ ‖WithLp.toLp 2 (trialPairPoint k, trialPairMultiplier k)‖) =O[atTop]
        (fun k ↦ ‖WithLp.toLp 2 (rhsPair k)‖) := by
    refine Asymptotics.IsBigO.of_bound (2 * inverseBound) ?_
    have hEventuallyObjective :
        ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rObjective :=
      hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrObjective)
    have hEventuallyConstraint :
        ∀ᶠ k in atTop, method.iterate k ∈ Metric.ball xStar rConstraint :=
      hIterateTendsto.eventually (Metric.ball_mem_nhds xStar hrConstraint)
    filter_upwards [eventually_ge_atTop 1, hEventuallyObjective, hEventuallyConstraint, hInverseBound]
      with k hk hkObjective hkConstraint hInv
    let x : LagrangeNewtonPoint n := method.iterate k
    let lam : LagrangeNewtonMultiplier m := method.multiplier k
    let p : LagrangeNewtonPoint n := trialPairPoint k
    let v : LagrangeNewtonMultiplier m := trialPairMultiplier k
    let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
    let A := problem.constraintGradientMatrix x
    have hObjectiveC2 :
        ContDiffAt ℝ 2 problem.objective x := by
      exact (hObjectiveBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkObjective)).of_le
        (by norm_num)
    have hConstraintVectorC3 :
        ContDiffAt ℝ 3 problem.constraintVector x :=
      hConstraintBallC3.contDiffAt (Metric.isOpen_ball.mem_nhds hkConstraint)
    have hConstraintC2 :
        ∀ i : Fin m, ContDiffAt ℝ 2 (problem.constraint i) x := by
      intro i
      exact
        (constraintContDiffAt_of_constraintVectorContDiffAt
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn')
          (hConstraintContDiffOn := hConstraintContDiffOn')
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
          (x := x)
          (hVectorContDiffAt := hConstraintVectorC3)
          i).of_le (by norm_num)
    have hSolve :
        (method.kktMatrixAt problem
            (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
            k).mulVec
          (Sum.elim p v) =
            Sum.elim (rhsPair k).1 (rhsPair k).2 := by
      -- Freeze the active-stage trial-pair equation on the short local owners before applying
      -- the derivative inverse estimate.
      simpa [x, lam, p, v, W, A, rhsPair, exactTrialPairRhsSlice, trialPairPoint,
        trialPairMultiplier] using!
        activeStage_trialPairErrorEquationAtLambdaStar
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hk (hNoTermination k hk)
    have hSystem :
        SatisfiesEqualityConstrainedQpKKTSystem
          W
          A
          (rhsPair k).1
          (rhsPair k).2
          p
          v :=
      (kktMatrix_mulVec_sumElim_iff W A (rhsPair k).1 (rhsPair k).2 p v).1 <| by
        simpa [x, lam, p, v, W, A, rhsPair, LagrangeNewtonMethod.kktMatrixAt_eq,
          EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using hSolve
    have hDerivativeImage :
        fderiv ℝ F (method.primalDualIterate k) (p, v) = rhsPair k := by
      -- Compose the live derivative formula with the exact trial-pair KKT system once.
      simpa [F, x, lam, p, v, rhsPair, LagrangeNewtonMethod.primalDualIterate_eq] using
        signedResidualStateFDeriv_apply_eq_of_kktSystem
          (method := method)
          (xStar := xStar)
          (lambdaStar := lambdaStar)
          (problem := problem)
          (hMethod := hMethod)
          (hObjectiveContDiffOn := hObjectiveContDiffOn')
          (hConstraintContDiffOn := hConstraintContDiffOn')
          (hSourceIterateTendsto := hSourceIterateTendsto)
          (hFullColumnRank := hFullColumnRank)
          (hSecondOrderSufficient := hSecondOrderSufficient)
          (x := x)
          (lam := lam)
          (p := p)
          (v := v)
          (rhs₁ := (rhsPair k).1)
          (rhs₂ := (rhsPair k).2)
          hObjectiveC2
          hConstraintC2
          hSystem
    have hProdBound :
        ‖(p, v)‖ ≤ inverseBound * ‖rhsPair k‖ := by
      calc
        ‖(p, v)‖ ≤
            ‖(fderiv ℝ F (method.primalDualIterate k)).inverse‖ *
              ‖fderiv ℝ F (method.primalDualIterate k) (p, v)‖ := by
                exact
                  norm_le_inverseNorm_mul_image
                    (fderiv ℝ F (method.primalDualIterate k))
                    hInv.1
                    (p, v)
        _ ≤ inverseBound * ‖fderiv ℝ F (method.primalDualIterate k) (p, v)‖ := by
              gcongr
              exact hInv.2
        _ = inverseBound * ‖rhsPair k‖ := by
              rw [hDerivativeImage]
    have hPairNormLe :
        ‖WithLp.toLp 2 (trialPairPoint k, trialPairMultiplier k)‖ ≤
          (2 * inverseBound) * ‖WithLp.toLp 2 (rhsPair k)‖ := by
      calc
        ‖WithLp.toLp 2 (trialPairPoint k, trialPairMultiplier k)‖
            ≤ 2 * ‖(p, v)‖ := by
                simpa [p, v, trialPairPoint, trialPairMultiplier] using
                  withLpNorm_le_two_mul_prodNorm
                    method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
                    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
                    (p, v)
        _ ≤ 2 * (inverseBound * ‖rhsPair k‖) := by
              gcongr
        _ ≤ 2 * (inverseBound * ‖WithLp.toLp 2 (rhsPair k)‖) := by
              gcongr
              exact
                prodNorm_le_withLpNorm
                  method xStar lambdaStar problem hMethod hObjectiveContDiffOn' hConstraintContDiffOn'
                  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
                  (rhsPair k)
        _ = (2 * inverseBound) * ‖WithLp.toLp 2 (rhsPair k)‖ := by ring
    simpa [trialPairPoint, trialPairMultiplier, rhsPair, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
      using hPairNormLe
  -- The derivative-level inverse transport reduces the trial-pair estimate to the rhs estimate.
  simpa [trialPairPoint, trialPairMultiplier] using hTrialPairVsRhs.trans hRhsBigO'

/-- Helper for Chapter12 Lemma 12.1.5: once the mixed-order trial-pair bound is available and the
current merit tail already satisfies the regular-zero quadratic lower bound, the full-step trial
merit is eventually smaller than `(1 - β)` times the current merit. This is the direct
rate-comparison route to eventual acceptance of `α = 1`. -/
private lemma eventuallyFullStepDecrease_of_mixedOrderTrialPair
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hMultiplierBounded :
      ∃ R : ℝ, 0 ≤ R ∧
        ∀ᶠ k in atTop, ‖method.multiplier k - lambdaStar‖ ≤ R)
    (hCurrentMeritZero :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
        atTop
        (nhds 0))
    (hTrialPair :
      (fun k ↦
        ‖WithLp.toLp 2
            (method.iterate k + method.pointDirection k - xStar,
              method.multiplier k + method.multiplierDirection k - lambdaStar)‖) =O[atTop]
        (fun k ↦
          ‖method.iterate k - xStar‖ *
            (‖method.iterate k - xStar‖ +
              ‖method.multiplier k - lambdaStar‖))) :
    ∀ᶠ k in atTop,
      lagrangeNewtonSufficientDecrease
        method.meritFunction
        method.beta
        (method.iterate k)
        (method.multiplier k)
        (method.pointDirection k)
        (method.multiplierDirection k)
        1 := by
  let currentPairNorm : ℕ → ℝ :=
    fun k ↦
      ‖WithLp.toLp 2
          (method.iterate k - xStar, method.multiplier k - lambdaStar)‖
  let currentPairNormSq : ℕ → ℝ := fun k ↦ currentPairNorm k ^ (2 : ℕ)
  let trialPairTail : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k ↦
      ( method.iterate k + method.pointDirection k
      , method.multiplier k + method.multiplierDirection k )
  let trialResidualNorm : ℕ → ℝ :=
    fun k ↦ ‖signedLagrangeNewtonResidualState problem (trialPairTail k)‖
  let trialMerit : ℕ → ℝ :=
    fun k ↦
      lagrangeNewtonMeritFunction
        problem
        (method.iterate k + method.pointDirection k)
        (method.multiplier k + method.multiplierDirection k)
  have hActualPairTendsto :
      Tendsto method.primalDualIterate atTop (nhds (xStar, lambdaStar)) :=
    actualPair_tendsto_root_of_currentMeritZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hCurrentMeritZero
  have hActualProdNormZero :
      Tendsto (fun k ↦ ‖method.primalDualIterate k - (xStar, lambdaStar)‖) atTop (nhds 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hActualPairTendsto)
  have hCurrentPairNormZero :
      Tendsto currentPairNorm atTop (nhds 0) := by
    have hCurrentPairBigO :
        currentPairNorm =O[atTop]
          (fun k ↦ ‖method.primalDualIterate k - (xStar, lambdaStar)‖) := by
      refine Asymptotics.IsBigO.of_bound 2 <| Filter.Eventually.of_forall fun k ↦ ?_
      have hkPairNormLe :
          currentPairNorm k ≤ 2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := by
        simpa [currentPairNorm, LagrangeNewtonMethod.primalDualIterate_eq, sub_eq_add_neg] using
          withLpNorm_le_two_mul_prodNorm
            method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
            hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
            (method.primalDualIterate k - (xStar, lambdaStar))
      have hCurrentPairNormNonneg : 0 ≤ currentPairNorm k := by
        simp [currentPairNorm]
      calc
        ‖currentPairNorm k‖ = currentPairNorm k := by
          rw [Real.norm_eq_abs, abs_of_nonneg hCurrentPairNormNonneg]
        _ ≤ 2 * ‖method.primalDualIterate k - (xStar, lambdaStar)‖ := hkPairNormLe
        _ = 2 * ‖‖method.primalDualIterate k - (xStar, lambdaStar)‖‖ := by
              rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hCurrentPairBigO.trans_tendsto hActualProdNormZero
  have hCurrentPairNormSqZero :
      Tendsto currentPairNormSq atTop (nhds 0) := by
    simpa [currentPairNormSq] using hCurrentPairNormZero.pow (2 : ℕ)
  have hTrialPairTail :
      Tendsto trialPairTail atTop (nhds (xStar, lambdaStar)) :=
    trialPairTail_tendstoRoot_of_mixedOrderBound
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hMultiplierBounded hTrialPair
  have hTrialResidualBigO :
      trialResidualNorm =O[atTop]
        (fun k ↦ ‖trialPairTail k - (xStar, lambdaStar)‖) :=
    signedResidualState_isBigO_error_of_tendsto
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      (z := trialPairTail)
      hTrialPairTail
  have hTrialProdToLp :
      (fun k ↦ ‖trialPairTail k - (xStar, lambdaStar)‖) =O[atTop]
        (fun k ↦
          ‖WithLp.toLp 2
              (method.iterate k + method.pointDirection k - xStar,
                method.multiplier k + method.multiplierDirection k - lambdaStar)‖) := by
    refine Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall fun k ↦ ?_
    have hk :
        ‖trialPairTail k - (xStar, lambdaStar)‖ ≤
          ‖WithLp.toLp 2
              (method.iterate k + method.pointDirection k - xStar,
                method.multiplier k + method.multiplierDirection k - lambdaStar)‖ := by
      simpa [trialPairTail, sub_eq_add_neg, add_assoc, add_left_comm, add_comm, Prod.norm_def] using
        prodNorm_le_withLpNorm
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
          (trialPairTail k - (xStar, lambdaStar))
    have hTrialTailNormNonneg : 0 ≤ ‖trialPairTail k - (xStar, lambdaStar)‖ := norm_nonneg _
    calc
      ‖‖trialPairTail k - (xStar, lambdaStar)‖‖ = ‖trialPairTail k - (xStar, lambdaStar)‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hTrialTailNormNonneg]
      _ ≤
        ‖WithLp.toLp 2
            (method.iterate k + method.pointDirection k - xStar,
              method.multiplier k + method.multiplierDirection k - lambdaStar)‖ := hk
      _ = 1 *
          ‖‖WithLp.toLp 2
              (method.iterate k + method.pointDirection k - xStar,
                method.multiplier k + method.multiplierDirection k - lambdaStar)‖‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
            ring
  have hTrialResidualCurrentSq :
      trialResidualNorm =O[atTop] currentPairNormSq := by
    exact
      (hTrialResidualBigO.trans hTrialProdToLp).trans hTrialPair |>.trans
        (mixedOrderSourceDenominator_isBigO_pairErrorSq
          method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient)
  let ⟨rawBound, hRawBound⟩ := hTrialResidualCurrentSq.bound
  let residualBound : ℝ := max rawBound 0
  have hResidualBound :
      ∀ᶠ k in atTop, trialResidualNorm k ≤ residualBound * currentPairNormSq k := by
    filter_upwards [hRawBound] with k hk
    calc
      trialResidualNorm k ≤ rawBound * currentPairNormSq k := by
        simpa [trialResidualNorm, currentPairNormSq, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _),
          abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using hk
      _ ≤ residualBound * currentPairNormSq k := by
            gcongr
            exact le_max_left rawBound 0
  rcases
      eventuallyCurrentMerit_ge_pairErrorSq_of_currentMeritZero
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
        hIterateTendsto hCurrentMeritZero with
    ⟨c, hc_pos, hCurrentLower⟩
  let threshold : ℝ := ((1 - method.beta) * c) / (4 * residualBound ^ (2 : ℕ) + 1)
  have hThresholdPos : 0 < threshold := by
    have hOneMinusBetaPos : 0 < 1 - method.beta := by
      linarith [method.beta_mem.1, method.beta_mem.2]
    positivity
  have hEventuallySmall :
      ∀ᶠ k in atTop, currentPairNormSq k < threshold :=
    (tendsto_order.1 hCurrentPairNormSqZero).2 _ hThresholdPos
  filter_upwards [hResidualBound, hCurrentLower, hEventuallySmall] with k hkResidual hkCurrent hkSmall
  have hTrialRootResidualLe :
      ‖WithLp.toLp 2
          (lagrangeNewtonRootResidual problem
            (method.iterate k + method.pointDirection k)
            (method.multiplier k + method.multiplierDirection k))‖ ≤
        2 * trialResidualNorm k := by
    have hProdEq :
        ‖signedLagrangeNewtonResidualState problem (trialPairTail k)‖ =
          ‖lagrangeNewtonRootResidual problem
              (method.iterate k + method.pointDirection k)
              (method.multiplier k + method.multiplierDirection k)‖ := by
      simpa [trialPairTail, signedLagrangeNewtonResidualState, signedLagrangeNewtonResidual,
        Prod.norm_def, norm_neg]
    calc
      ‖WithLp.toLp 2
          (lagrangeNewtonRootResidual problem
            (method.iterate k + method.pointDirection k)
            (method.multiplier k + method.multiplierDirection k))‖
          ≤
        2 *
          ‖lagrangeNewtonRootResidual problem
              (method.iterate k + method.pointDirection k)
              (method.multiplier k + method.multiplierDirection k)‖ := by
              exact
                withLpNorm_le_two_mul_prodNorm
                  method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
                  hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
                  (lagrangeNewtonRootResidual problem
                    (method.iterate k + method.pointDirection k)
                    (method.multiplier k + method.multiplierDirection k))
      _ = 2 * trialResidualNorm k := by
            simpa [trialResidualNorm] using congrArg (fun t : ℝ ↦ 2 * t) hProdEq.symm
  have hTrialMeritUpper :
      trialMerit k ≤ 4 * residualBound ^ (2 : ℕ) * currentPairNormSq k ^ (2 : ℕ) := by
    have hRootResidualBound :
        ‖WithLp.toLp 2
            (lagrangeNewtonRootResidual problem
              (method.iterate k + method.pointDirection k)
              (method.multiplier k + method.multiplierDirection k))‖ ≤
          2 * (residualBound * currentPairNormSq k) := by
      calc
        ‖WithLp.toLp 2
            (lagrangeNewtonRootResidual problem
              (method.iterate k + method.pointDirection k)
              (method.multiplier k + method.multiplierDirection k))‖
            ≤ 2 * trialResidualNorm k := hTrialRootResidualLe
        _ ≤ 2 * (residualBound * currentPairNormSq k) := by
              gcongr
    have hSquare :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hRootResidualBound
    calc
      trialMerit k =
        ‖WithLp.toLp 2
            (lagrangeNewtonRootResidual problem
              (method.iterate k + method.pointDirection k)
              (method.multiplier k + method.multiplierDirection k))‖ ^ (2 : ℕ) := by
              simp [trialMerit, lagrangeNewtonMeritFunction_eq]
      _ ≤ (2 * (residualBound * currentPairNormSq k)) ^ (2 : ℕ) := by
            simpa [pow_two] using hSquare
      _ = 4 * residualBound ^ (2 : ℕ) * currentPairNormSq k ^ (2 : ℕ) := by
            ring
  have hCoeffBound :
      (4 * residualBound ^ (2 : ℕ) + 1) * currentPairNormSq k ≤ (1 - method.beta) * c := by
    have hkLe : currentPairNormSq k ≤ threshold := le_of_lt hkSmall
    calc
      (4 * residualBound ^ (2 : ℕ) + 1) * currentPairNormSq k
          ≤ (4 * residualBound ^ (2 : ℕ) + 1) * threshold := by
              gcongr
      _ = (1 - method.beta) * c := by
            dsimp [threshold]
            have hDenomNe : (4 * residualBound ^ (2 : ℕ) + 1 : ℝ) ≠ 0 := by
              positivity
            field_simp [hDenomNe]
  have hTrialVsLower :
      trialMerit k ≤ (1 - method.beta) * (c * currentPairNormSq k) := by
    calc
      trialMerit k ≤ 4 * residualBound ^ (2 : ℕ) * currentPairNormSq k ^ (2 : ℕ) := hTrialMeritUpper
      _ ≤ (4 * residualBound ^ (2 : ℕ) + 1) * currentPairNormSq k ^ (2 : ℕ) := by
            have hSqNonneg : 0 ≤ currentPairNormSq k ^ (2 : ℕ) := by positivity
            nlinarith
      _ = ((4 * residualBound ^ (2 : ℕ) + 1) * currentPairNormSq k) * currentPairNormSq k := by
            ring
      _ ≤ ((1 - method.beta) * c) * currentPairNormSq k := by
            gcongr
      _ = (1 - method.beta) * (c * currentPairNormSq k) := by
            ring
  have hTargetLe :
      trialMerit k ≤
        (1 - method.beta) * method.meritFunction (method.iterate k) (method.multiplier k) := by
    have hOneMinusBetaNonneg : 0 ≤ 1 - method.beta := by
      linarith [method.beta_mem.2]
    calc
      trialMerit k ≤ (1 - method.beta) * (c * currentPairNormSq k) := hTrialVsLower
      _ ≤ (1 - method.beta) * method.meritFunction (method.iterate k) (method.multiplier k) := by
            gcongr
  rw [lagrangeNewtonSufficientDecrease_iff]
  simpa [trialMerit, hMethod.meritFunction_eq, lagrangeNewtonTrialPoint_eq,
    lagrangeNewtonTrialMultiplier_eq] using hTargetLe

set_option maxHeartbeats 640000 in
/-- A regular subsequence suffices to force zero merit, then the Newton estimates
apply on the entire tail. -/
private lemma trialPairErrorAndFullStepDecrease_of_noTermination
    (hRegular : method.HasRegularSubsequence problem)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    ((fun k ↦
        ‖WithLp.toLp 2
            (method.iterate k + method.pointDirection k - xStar,
              method.multiplier k + method.multiplierDirection k - lambdaStar)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖))) ∧
      (∀ᶠ k in atTop,
        lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate k)
          (method.multiplier k)
          (method.pointDirection k)
          (method.multiplierDirection k)
          1) := by
  have hMultiplierBounded :=
    eventually_multiplierError_bounded
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hNoTermination hIterateTendsto
  obtain ⟨χ, C, hχ, hC, hInv⟩ := hRegular hNoTermination
  have hSel : Tendsto (fun k ↦ method.iterate (χ k + 1)) atTop (nhds xStar) :=
    hIterateTendsto.comp ((Filter.tendsto_add_atTop_nat 1).comp hχ.tendsto_atTop)
  have hSol := selectedShiftedUnknown_tendsto_zero_of_selectedInverse
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient (χ := χ)
    hNoTermination hC hSel hInv
  rw [nhds_prod_eq] at hSol
  have hx : Tendsto (fun k ↦ method.iterate (χ k + 1) + method.pointDirection (χ k + 1))
      atTop (nhds xStar) := by simpa only [add_zero] using hSel.add hSol.fst
  have hl : Tendsto
      (fun k ↦ method.multiplier (χ k + 1) + method.multiplierDirection (χ k + 1))
      atTop (nhds lambdaStar) := by
    simpa only [sub_add_cancel, zero_add] using hSol.snd.add_const lambdaStar
  have hRootMeritZero :
      lagrangeNewtonMeritFunction problem xStar lambdaStar = 0 := by
    rw [lagrangeNewtonMeritFunction_eq_zero_iff, isLagrangeNewtonRoot_iff]
    simpa [signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq] using
      signedLagrangeNewtonResidual_at_lambdaStar
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hTrialMeritZero :
      Tendsto (fun k ↦ lagrangeNewtonMeritFunction problem
        (method.iterate (χ k + 1) + method.pointDirection (χ k + 1))
        (method.multiplier (χ k + 1) + method.multiplierDirection (χ k + 1))) atTop (nhds 0) := by
    rw [← hRootMeritZero]
    have hpair := (lagrangeNewtonMeritFunction_continuousAt_pair
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lambdaStar).tendsto.comp
        (hx.prodMk_nhds hl)
    exact hpair
  have hCurrentMeritZero :
      Tendsto
        (fun k : ℕ ↦ method.meritFunction (method.iterate k) (method.multiplier k))
        atTop
        (nhds 0) :=
    currentMerit_tendsto_zero_of_trialMeritZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hNoTermination
      (χ := χ) hTrialMeritZero
  -- Only after the current merit is known to vanish do we open the live derivative inverse and
  -- assemble the exact rhs estimate for the trial-pair equation.
  have hEventuallyInverse :
      ∃ inverseBound : ℝ,
        0 ≤ inverseBound ∧
          ∀ᶠ k in atTop,
            (fderiv ℝ (signedLagrangeNewtonResidualState problem) (method.primalDualIterate k)).IsInvertible ∧
              ‖(fderiv ℝ (signedLagrangeNewtonResidualState problem) (method.primalDualIterate k)).inverse‖ ≤
                inverseBound :=
    eventuallyLiveFDerivInverseBound_of_currentMeritZero
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hIterateTendsto hCurrentMeritZero
  have hRhsBigO :
      (fun k ↦ ‖WithLp.toLp 2
          (exactTrialPairRhsSlice method xStar lambdaStar problem k)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) :=
    exactTrialPairRhsSlice_isBigO_mixedOrderSource
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hIterateTendsto
  have hTrialPair :
      (fun k ↦
        ‖WithLp.toLp 2
            (method.iterate k + method.pointDirection k - xStar,
              method.multiplier k + method.multiplierDirection k - lambdaStar)‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) :=
    trialPairNorm_isBigO_of_eventualFDerivInverseBound
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hNoTermination hEventuallyInverse hRhsBigO
  have hEventuallyFullStepDecrease :
      ∀ᶠ k in atTop,
        lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate k)
          (method.multiplier k)
          (method.pointDirection k)
          (method.multiplierDirection k)
          1 :=
    eventuallyFullStepDecrease_of_mixedOrderTrialPair
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
      hNoTermination hIterateTendsto hMultiplierBounded hCurrentMeritZero hTrialPair
  exact ⟨hTrialPair, hEventuallyFullStepDecrease⟩

/-- Helper for Chapter12 Lemma 12.1.5: on a run with no terminated stage, the actual Algorithm
12.1.1 primal-dual error sum should satisfy the textbook one-step bound. -/
private theorem actualErrorSum_succ_isBigO_of_noTermination
    (hRegular : method.HasRegularSubsequence problem)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦
      ‖method.iterate (k + 1) - xStar‖ +
        ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  have hReduceToTrialPair :
      (∀ᶠ k in atTop,
        lagrangeNewtonSufficientDecrease
          method.meritFunction
          method.beta
          (method.iterate k)
          (method.multiplier k)
          (method.pointDirection k)
          (method.multiplierDirection k)
          1) →
        ((fun k ↦
            ‖WithLp.toLp 2
                ( method.iterate k + method.pointDirection k - xStar
                , method.multiplier k + method.multiplierDirection k - lambdaStar )‖) =O[atTop]
          (fun k ↦
            ‖method.iterate k - xStar‖ *
              (‖method.iterate k - xStar‖ +
                ‖method.multiplier k - lambdaStar‖))) →
        (fun k ↦
          ‖method.iterate (k + 1) - xStar‖ +
            ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
          (fun k ↦
            ‖method.iterate k - xStar‖ *
              (‖method.iterate k - xStar‖ +
                ‖method.multiplier k - lambdaStar‖)) := by
    intro hEventuallyFullStepDecrease hTrialPair
    have hEventuallyFullStep :
        ∀ᶠ k in atTop, method.stepSizeAt k = 1 :=
      eventually_stepSizeAt_eq_one_of_eventuallyFullStepDecrease
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
        hNoTermination hEventuallyFullStepDecrease
    -- The new closing layer is stable: only the trial-pair estimate and eventual full-step
    -- acceptance remain to be proved.
    exact
      actualErrorSum_succ_isBigO_of_trialPairError
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient
        hTrialPair hEventuallyFullStep hNoTermination
  -- Route correction: isolate the remaining quantitative source argument in one helper so the
  -- main theorem now reduces to the already verified trial-pair-to-actual-step transfer.
  rcases
      trialPairErrorAndFullStepDecrease_of_noTermination
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hRegular hNoTermination
        hIterateTendsto with
    ⟨hTrialPair, hEventuallyFullStepDecrease⟩
  exact hReduceToTrialPair hEventuallyFullStepDecrease hTrialPair

/-- Helper for Chapter12 Lemma 12.1.5: under no termination, the source next-step scalar error
is exactly the raw next-step scalar error because the source and actual primal-dual owners agree
stagewise. -/
private lemma sourceNextErrorSum_eq_actual_of_noTermination
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    (fun k ↦
      ‖(method.sourcePrimalDualIterate (k + 1)).1 - xStar‖ +
        ‖(method.sourcePrimalDualIterate (k + 1)).2 - lambdaStar‖) =
      (fun k ↦
        ‖method.iterate (k + 1) - xStar‖ +
          ‖method.multiplier (k + 1) - lambdaStar‖) := by
  -- Rewrite each source-side successor through the no-termination identification at stage `k + 1`.
  funext k
  have hk :
      method.sourcePrimalDualIterate (k + 1) = method.primalDualIterate (k + 1) :=
    sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination (k + 1)
  simpa [LagrangeNewtonMethod.primalDualIterate_eq] using
    congrArg
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        ‖z.1 - xStar‖ + ‖z.2 - lambdaStar‖)
      hk

/-- Helper for Chapter12 Lemma 12.1.5: under no termination, the source-side scalar denominator
matches the raw actual denominator because both primal-dual sequences coincide pointwise. -/
private lemma sourceCurrentErrorProduct_eq_actual_of_noTermination
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    (fun k ↦
      ‖(method.sourcePrimalDualIterate k).1 - xStar‖ *
        (‖(method.sourcePrimalDualIterate k).1 - xStar‖ +
          ‖(method.sourcePrimalDualIterate k).2 - lambdaStar‖)) =
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  -- Rewrite each source-side denominator term through the same stagewise owner identification.
  funext k
  have hk :
      method.sourcePrimalDualIterate k = method.primalDualIterate k :=
    sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination k
  simpa [LagrangeNewtonMethod.primalDualIterate_eq] using
    congrArg
      (fun z : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
        ‖z.1 - xStar‖ * (‖z.1 - xStar‖ + ‖z.2 - lambdaStar‖))
      hk

/-- Internal source-sequence scalar bridge supporting the source-facing export of
Lemma 12.1.5. -/
private theorem sourceErrorSum_succ_isBigO_aux
    (hRegular : method.HasRegularSubsequence problem) :
    (fun k ↦
      ‖(method.sourcePrimalDualIterate (k + 1)).1 - xStar‖ +
        ‖(method.sourcePrimalDualIterate (k + 1)).2 - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖(method.sourcePrimalDualIterate k).1 - xStar‖ *
          (‖(method.sourcePrimalDualIterate k).1 - xStar‖ +
            ‖(method.sourcePrimalDualIterate k).2 - lambdaStar‖)) := by
  classical
  by_cases hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j
  · have hTailPairStar :
        ∀ᶠ k in atTop, method.sourcePrimalDualIterate k = (xStar, lambdaStar) :=
      sourceTail_eventually_eq_rootPair_of_terminated
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hTerminated
    have hTailNextPair :
        ∀ᶠ k in atTop, method.sourcePrimalDualIterate (k + 1) = (xStar, lambdaStar) := by
      -- Shifting the eventual frozen tail by one index preserves the same constant root pair.
      simpa using (Filter.tendsto_add_atTop_nat 1).eventually hTailPairStar
    -- Once the source sequence has frozen at the root pair, the next-step scalar error is
    -- eventually zero, so the Big-O estimate is immediate.
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [hTailNextPair] with k hk
    simp [hk]
  · have hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
      intro j hj
      exact fun hjTerm ↦ hTerminated ⟨j, hj, hjTerm⟩
    have hActualEq :
        ∀ᶠ k in atTop, method.iterate k = (method.sourcePrimalDualIterate k).1 := by
      -- On a completely active run, the source primal sequence is the actual iterate sequence.
      filter_upwards [Filter.Eventually.of_forall fun k ↦
        sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination k]
        with k hk
      simpa [hk, LagrangeNewtonMethod.primalDualIterate_eq]
    have hIterateTendsto : Tendsto method.iterate atTop (nhds xStar) := by
      have hActualEqSymm :
          ∀ᶠ k in atTop, (fun i ↦ (method.sourcePrimalDualIterate i).1) k = method.iterate k :=
        hActualEq.mono fun _ hk ↦ hk.symm
      exact Tendsto.congr' hActualEqSymm hSourceIterateTendsto
    have hActual :
        (fun k ↦
          ‖method.iterate (k + 1) - xStar‖ +
            ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
          (fun k ↦
            ‖method.iterate k - xStar‖ *
              (‖method.iterate k - xStar‖ +
                ‖method.multiplier k - lambdaStar‖)) :=
      actualErrorSum_succ_isBigO_of_noTermination
        method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hRegular hNoTermination
        hIterateTendsto
    simpa
      [sourceNextErrorSum_eq_actual_of_noTermination
        (method := method) (xStar := xStar) (lambdaStar := lambdaStar) (problem := problem)
        (hMethod := hMethod) (hObjectiveContDiffOn := hObjectiveContDiffOn)
        (hConstraintContDiffOn := hConstraintContDiffOn)
        (hSourceIterateTendsto := hSourceIterateTendsto) (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient) hNoTermination,
       sourceCurrentErrorProduct_eq_actual_of_noTermination
        (method := method) (xStar := xStar) (lambdaStar := lambdaStar) (problem := problem)
        (hMethod := hMethod) (hObjectiveContDiffOn := hObjectiveContDiffOn)
        (hConstraintContDiffOn := hConstraintContDiffOn)
        (hSourceIterateTendsto := hSourceIterateTendsto) (hFullColumnRank := hFullColumnRank)
        (hSecondOrderSufficient := hSecondOrderSufficient) hNoTermination] using
      hActual

omit hSourceIterateTendsto in
/-- Compatibility bridge: on a run with no terminated stage, the source-facing frozen sequence
agrees with the recorded iterate and multiplier sequences, so Lemma 12.1.5 transfers to the raw
surface used by downstream consumers. -/
private theorem rawErrorSum_succ_isBigO_aux
    (hRegular : method.HasRegularSubsequence problem)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦
      ‖method.iterate (k + 1) - xStar‖ +
        ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) := by
  have hSourceIterateTendsto :
      Tendsto (fun k ↦ (method.sourcePrimalDualIterate k).1) atTop (nhds xStar) := by
    -- On a completely active run, the source-facing primal sequence is the actual iterate sequence.
    have hActualEq :
        ∀ᶠ k in atTop, method.iterate k = (method.sourcePrimalDualIterate k).1 := by
      filter_upwards [Filter.Eventually.of_forall fun k ↦
        sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method hNoTermination k]
        with k hk
      simpa [hk, LagrangeNewtonMethod.primalDualIterate_eq]
    exact Tendsto.congr' hActualEq hIterateTendsto
  have hSource :=
    sourceErrorSum_succ_isBigO_aux
      method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hRegular
  simpa
    [sourceNextErrorSum_eq_actual_of_noTermination
      (method := method) (xStar := xStar) (lambdaStar := lambdaStar) (problem := problem)
      (hMethod := hMethod) (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto) (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient) hNoTermination,
     sourceCurrentErrorProduct_eq_actual_of_noTermination
      (method := method) (xStar := xStar) (lambdaStar := lambdaStar) (problem := problem)
      (hMethod := hMethod) (hObjectiveContDiffOn := hObjectiveContDiffOn)
      (hConstraintContDiffOn := hConstraintContDiffOn)
      (hSourceIterateTendsto := hSourceIterateTendsto) (hFullColumnRank := hFullColumnRank)
      (hSecondOrderSufficient := hSecondOrderSufficient) hNoTermination] using
    hSource

omit problem hMethod hObjectiveContDiffOn hConstraintContDiffOn hFullColumnRank
  hSecondOrderSufficient in
/-- On an infinite run the source iterates coincide with the recorded iterates. -/
private theorem active_primal_limit
    (live : ∀ k : ℕ, 1 ≤ k → ¬method.terminatedAt k) :
    Tendsto method.iterate atTop (nhds xStar) := by
  refine hSourceIterateTendsto.congr' (Eventually.of_forall fun k => ?_)
  rw [sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method live k]
  rfl

/-- Under the printed local hypotheses, vanishing merit puts the whole tail
near a regular zero. The subsequence can be taken to be the identity. -/
theorem regular_of_merit_tendsto_zero
    (hz : (∀ k : ℕ, 1 ≤ k → ¬method.terminatedAt k) →
      Tendsto (fun k => method.meritFunction (method.iterate k) (method.multiplier k))
        atTop (nhds 0)) :
    method.HasRegularSubsequence problem := by
  intro live
  have hx := active_primal_limit method xStar hSourceIterateTendsto live
  obtain ⟨C, hC, ht⟩ := eventuallyLiveFDerivInverseBound_of_currentMeritZero
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hx (hz live)
  refine ⟨id, C, strictMono_id, hC, ?_⟩
  exact (tendsto_add_atTop_nat 1).eventually ht

/-- A regular subsequence forces full steps on the entire live tail. -/
theorem full_steps_of_regular (hr : method.HasRegularSubsequence problem)
    (live : ∀ k : ℕ, 1 ≤ k → ¬method.terminatedAt k) :
    ∀ᶠ k in atTop, method.stepSizeAt k = 1 := by
  have hx := active_primal_limit method xStar hSourceIterateTendsto live
  have hd := trialPairErrorAndFullStepDecrease_of_noTermination
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hr live hx
  exact eventually_stepSizeAt_eq_one_of_eventuallyFullStepDecrease
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient live hd.2

/-- Under the other assumptions of Theorem 12.1.4 the extra regularity
hypothesis has an equivalent formulation involving only the step lengths. -/
theorem regular_iff_persistent :
    method.HasRegularSubsequence problem ↔ method.PersistentSteps := by
  constructor
  · intro hr
    exact method.persistentSteps_of_full
      (full_steps_of_regular method xStar lambdaStar problem hMethod hObjectiveContDiffOn
        hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hr)
  · intro hs
    exact regular_of_merit_tendsto_zero method xStar lambdaStar problem hMethod
      hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
      hSecondOrderSufficient (method.merit_tendsto_zero hs)

/-- The multiplier conclusion is strong enough to imply the step criterion.
This direction uses only continuity of the merit at the target pair and the
regularity of that pair, before applying the full-step result. -/
theorem persistent_of_multiplier_limit
    (ht : Tendsto (fun k => (method.sourcePrimalDualIterate k).2) atTop (nhds lambdaStar)) :
    method.PersistentSteps := by
  apply (regular_iff_persistent method xStar lambdaStar problem hMethod
    hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
    hSecondOrderSufficient).mp
  apply regular_of_merit_tendsto_zero method xStar lambdaStar problem hMethod
    hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
    hSecondOrderSufficient
  intro live
  have hzero : lagrangeNewtonMeritFunction problem xStar lambdaStar = 0 := by
    rw [lagrangeNewtonMeritFunction_eq_zero_iff, isLagrangeNewtonRoot_iff]
    simpa [signedLagrangeNewtonResidual, lagrangeNewtonRootResidual_eq] using
      signedLagrangeNewtonResidual_at_lambdaStar method xStar lambdaStar problem hMethod
        hObjectiveContDiffOn hConstraintContDiffOn hSourceIterateTendsto hFullColumnRank
        hSecondOrderSufficient
  have hh := (lagrangeNewtonMeritFunction_continuousAt_pair
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient lambdaStar).tendsto.comp
      (hSourceIterateTendsto.prodMk_nhds ht)
  rw [hMethod.meritFunction_eq, ← hzero]
  refine hh.congr' (Eventually.of_forall fun k => ?_)
  simp only [Function.comp_apply,
    sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination method live k]
  rfl

end Main

end LagrangeNewtonMethod

namespace LagrangeNewtonMethod

/-- Chapter12 Lemma 12.1.5: under the assumptions of Theorem 12.1.4, the source scalar
primal-dual error quantity
`‖x_k - xStar‖ + ‖λ_k - lambdaStar‖`
satisfies
`‖x_(k + 1) - xStar‖ + ‖λ_(k + 1) - lambdaStar‖
  = O(‖x_k - xStar‖ * (‖x_k - xStar‖ + ‖λ_k - lambdaStar‖))`
along the source-facing sequence generated by Algorithm 12.1.1, which freezes after the first
terminated stage. For a nonterminating run, we explicitly require a subsequence on
which the signed KKT operators have uniformly bounded inverses. -/
theorem sourceErrorSum_succ_isBigO
    (problem : EqualityConstrainedProblem n m)
    (hRegular : method.HasRegularSubsequence problem)
    (hMethod :
      method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
    (hConstraintContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n),
        s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
    (hSourceIterateTendsto :
      Tendsto (fun k ↦ (method.sourcePrimalDualIterate k).1) atTop (nhds xStar))
    (hFullColumnRank :
      Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar) :
    (fun k ↦
      ‖(method.sourcePrimalDualIterate (k + 1)).1 - xStar‖ +
        ‖(method.sourcePrimalDualIterate (k + 1)).2 - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖(method.sourcePrimalDualIterate k).1 - xStar‖ *
          (‖(method.sourcePrimalDualIterate k).1 - xStar‖ +
            ‖(method.sourcePrimalDualIterate k).2 - lambdaStar‖)) :=
  LagrangeNewtonMethod.sourceErrorSum_succ_isBigO_aux
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hSourceIterateTendsto hFullColumnRank hSecondOrderSufficient hRegular

/-- Restricted no-termination compatibility bridge for Lemma 12.1.5.

For the totalized owner `method.iterate` / `method.multiplier`, the raw one-step estimate is
source-faithful only along a run with no terminated stage. After termination, Step 4 imposes no
continuation constraint on the recorded raw tail, so the source-facing public theorem for
Lemma 12.1.5 remains `sourceErrorSum_succ_isBigO` on `method.sourcePrimalDualIterate`. -/
theorem rawErrorSum_succ_isBigO_of_no_termination
    (problem : EqualityConstrainedProblem n m)
    (hRegular : method.HasRegularSubsequence problem)
    (hMethod :
      method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
    (hConstraintContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n),
        s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
    (hFullColumnRank :
      Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar)) :
    (fun k ↦
      ‖method.iterate (k + 1) - xStar‖ +
        ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) :=
  LagrangeNewtonMethod.rawErrorSum_succ_isBigO_aux
    method xStar lambdaStar problem hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hFullColumnRank hSecondOrderSufficient hRegular hNoTermination hIterateTendsto

/-- Conservative raw iterate/multiplier export for Chapter12 Lemma 12.1.5.

The source-facing sequence freezes after the first terminated stage, but the totalized raw owners
`method.iterate` and `method.multiplier` are unconstrained there. Therefore the raw scalar estimate
is source-faithful only under the explicit no-termination hypothesis, and this theorem is just the
named re-export of `rawErrorSum_succ_isBigO_of_no_termination`. -/
theorem rawErrorSum_succ_isBigO
    (problem : EqualityConstrainedProblem n m)
    (hRegular : method.HasRegularSubsequence problem)
    (hMethod :
      method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
    (hConstraintContDiffOn :
      ∃ s : Set (LagrangeNewtonPoint n),
        s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
    (hIterateTendsto : Tendsto method.iterate atTop (nhds xStar))
    (hFullColumnRank :
      Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
    (hSecondOrderSufficient :
      problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    (fun k ↦
      ‖method.iterate (k + 1) - xStar‖ +
        ‖method.multiplier (k + 1) - lambdaStar‖) =O[atTop]
      (fun k ↦
        ‖method.iterate k - xStar‖ *
          (‖method.iterate k - xStar‖ +
            ‖method.multiplier k - lambdaStar‖)) :=
  rawErrorSum_succ_isBigO_of_no_termination
    method xStar lambdaStar problem hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hFullColumnRank hSecondOrderSufficient hNoTermination hIterateTendsto

end LagrangeNewtonMethod

end Lemma1215

end
