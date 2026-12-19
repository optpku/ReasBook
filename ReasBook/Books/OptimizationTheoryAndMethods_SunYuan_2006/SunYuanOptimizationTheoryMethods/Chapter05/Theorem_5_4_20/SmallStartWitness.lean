/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15

noncomputable section

namespace Chapter05Theorem5420SmallStartWitness

open Lean Elab Term Meta
open scoped MatrixOrder
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Operator" => Point →L[ℝ] Point

/-- Helper for Chapter05 Theorem 5.4.20: parse a dotted private-name string into the exact `Name`
used by the compiled 5.4.15 witness layer. This keeps the bridge to the original theorem-local
helpers explicit and localized to this support file. -/
private def parsePrivateBridgeName (s : String) : Name :=
  (s.splitOn ".").foldl
    (fun n part =>
      match part.toNat? with
      | some k => Name.num n k
      | none => Name.str n part)
    Name.anonymous

/-- Helper for Chapter05 Theorem 5.4.20: elaborate one compiled private declaration from
`Theorem_5_4_15` by its exact environment name, so this item can reuse the finished witness
machinery without copying that proof layer. -/
elab "privateBridge% " s:str : term => do
  let e ← mkConstWithFreshMVarLevels (parsePrivateBridgeName s.getString)
  return e

/-- Helper for Chapter05 Theorem 5.4.20: reuse the weighted coupled-domain owner from the finished
5.4.15 witness layer, where membership records the local ball plus the stagewise weighted budget.
-/
private abbrev stoppingPosDefCoupledDomBridge
    (xStar : Point) (DFstar : Operator) (Γ0 ρ δc : ℝ) :
    Set (Point × Operator) :=
  (privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.dfpStoppingPosDefCoupledDom_local")
    xStar
    DFstar
    Γ0
    ρ
    δc

/-- Helper for Chapter05 Theorem 5.4.20: reuse the reachable positive-definite coupled domain from
the finished 5.4.15 explicit-orbit proof. -/
private abbrev stoppingReachablePosDefDomBridge
    (xStar : Point) (DFstar : Operator) (Γ0 ρ δc : ℝ) :
    Set (Point × Operator) :=
  (privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.dfpStoppingReachablePosDefDom_local")
    xStar
    DFstar
    Γ0
    ρ
    δc

/-- Helper for Chapter05 Theorem 5.4.20: the finished 5.4.15 witness layer already transports the
weighted coupled budget to the public Lyapunov domain after paying the fixed square-root
coefficient once. -/
private theorem stoppingPosDefCoupledDom_subsetLyapunovBridge
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hΓ0 : 0 ≤ Γ0) :
    stoppingPosDefCoupledDomBridge
        h.xStar
        (fderiv ℝ (gradient f) h.xStar)
        Γ0
        ρ
        δc ⊆
      dfpStoppingLyapunovDom
        h.xStar
        (fderiv ℝ (gradient f) h.xStar)
        ρ
        (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc)) := by
  -- Reuse the original transport lemma instead of rebuilding the weighted-to-ambient bridge.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.dfpStoppingPosDefCoupledDom_subset_lyapunovDom_local")
      h
      hΓ0
      : stoppingPosDefCoupledDomBridge
            h.xStar
            (fderiv ℝ (gradient f) h.xStar)
            Γ0
            ρ
            δc ⊆
          dfpStoppingLyapunovDom
            h.xStar
            (fderiv ℝ (gradient f) h.xStar)
            ρ
            (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc)))

/-- Helper for Chapter05 Theorem 5.4.20: the finished 5.4.15 small-seed theorem already produces a
reachable positive-definite coupled state from sufficiently small initial data. -/
private theorem stoppingInitialPosDefCoupledSeedBridge
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hΓ0 : 0 ≤ Γ0)
    (hρ_pos : 0 < ρ)
    (hδc_pos : 0 < δc) :
    ∃ ε > 0, ∃ δ > 0, ∀ ⦃x0 : Point⦄ ⦃B0 : Operator⦄,
      ‖x0 - h.xStar‖ < ε →
      ‖B0 - fderiv ℝ (gradient f) h.xStar‖ < δ →
      (x0, B0) ∈
          stoppingPosDefCoupledDomBridge
            h.xStar
            (fderiv ℝ (gradient f) h.xStar)
            Γ0
            ρ
            δc ∧
        B0.IsInvertible := by
  -- Keep the seed-preparation step on the already finished explicit-coupled-budget surface.
  simpa [stoppingPosDefCoupledDomBridge] using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.dfpStoppingInitialPosDefCoupledSeed_local")
      h
      hΓ0
      hρ_pos
      hδc_pos
      :
        ∃ ε > 0, ∃ δ > 0, ∀ ⦃x0 : Point⦄ ⦃B0 : Operator⦄,
          ‖x0 - h.xStar‖ < ε →
          ‖B0 - fderiv ℝ (gradient f) h.xStar‖ < δ →
          (x0, B0) ∈
              stoppingPosDefCoupledDomBridge
                h.xStar
                (fderiv ℝ (gradient f) h.xStar)
                Γ0
                ρ
                δc ∧
            B0.IsInvertible)

/-- Helper for Chapter05 Theorem 5.4.20: from one reachable positive-definite coupled state, the
finished 5.4.15 explicit-orbit step chooses the next Jacobian matrix while preserving the weighted
budget and the half-rate point contraction. -/
private theorem stoppingChosenOrbitStepBridge
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hρ_pos : 0 < ρ)
    (hρle : ρ ≤ h.ε)
    (hOneThirdBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    (hΓ0 : 0 ≤ Γ0)
    (hGammaDom : h.γ ≤ Γ0)
    (hWeightedGammaDom :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤ Γ0)
    {stageCoeff δStage ρInv ξ : ℝ}
    (hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff)
    (hStageCoeff_one : 1 ≤ stageCoeff)
    (hδc_nonneg : 0 ≤ δc)
    (hδStage : δStage = stageCoeff * δc)
    (hInvRadius : 2 * δStage < ρInv)
    (hInvBound :
      ∀ ⦃B : Operator⦄,
        ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρInv →
        ‖B.inverse‖ ≤ ξ)
    (hξ_pos : 0 < ξ)
    (hδStage_le : δStage ≤ 3 / (26 * ξ))
    {x : Point} {B : Operator}
    (hdom :
      (x, B) ∈
        stoppingReachablePosDefDomBridge
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc) :
    ∃ Bnext,
      Bnext ∈ dfpStoppingUpdateFunction f x B ∧
      (quasiNewtonNextIterate (gradient f) x B, Bnext) ∈
        stoppingReachablePosDefDomBridge
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc ∧
      ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - h.xStar‖ := by
  -- Keep the orbit recursion on the repaired 5.4.15 successor theorem.
  simpa using
    ((privateBridge%
      "_private.SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15.0.dfpStoppingChosenOrbitStep_local")
      h
      hρ_pos
      hρle
      hOneThirdBall
      hcurvBall
      hΓ0
      hGammaDom
      hWeightedGammaDom
      hTubeCoeff
      hStageCoeff_one
      hδc_nonneg
      hδStage
      hInvRadius
      hInvBound
      hξ_pos
      hδStage_le
      hdom
      : ∃ Bnext,
          Bnext ∈ dfpStoppingUpdateFunction f x B ∧
          (quasiNewtonNextIterate (gradient f) x B, Bnext) ∈
            stoppingReachablePosDefDomBridge
              h.xStar
              (fderiv ℝ (gradient f) h.xStar)
              Γ0
              ρ
              δc ∧
          ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
            (1 / 2 : ℝ) * ‖x - h.xStar‖)

/-- Helper for Chapter05 Theorem 5.4.20: the theorem-local stopping-aware Jacobian update owner
is exactly the canonical Chapter 5.4.15 owner, kept under the local name expected by the main
theorem file. -/
def dfpStoppingUpdateFunction_local
    (f : Point → ℝ) :
    JacobianUpdateFunction Point :=
  dfpStoppingUpdateFunction f

/-- Helper for Chapter05 Theorem 5.4.20: the theorem-local Lyapunov-domain owner is exactly the
canonical Chapter 5.4.15 owner, kept under the local name expected by the main theorem file. -/
def dfpStoppingLyapunovDom_local
    (xStar : Point) (DFstar : Operator) (ρ δ : ℝ) :
    Set (Point × Operator) :=
  dfpStoppingLyapunovDom xStar DFstar ρ δ

/-- Helper for Chapter05 Theorem 5.4.20: a stopping-aware Jacobian iteration on the local ball
can be reused on the original domain by the canonical Chapter 5.4.15 transport. -/
abbrev jacobianIteration_ofBallSubsetDomain_local
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (AJ :
      JacobianQuasiNewtonIteration
        (Metric.ball h.xStar h.ε)
        (gradient f)
        domU
        (dfpStoppingUpdateFunction_local f)
        x0
        B0) :
    JacobianQuasiNewtonIteration
      D
      (gradient f)
      domU
      (dfpStoppingUpdateFunction_local f)
      x0
      B0 :=
  jacobianIteration_ofBallSubsetDomain h AJ

/-- Helper for Chapter05 Theorem 5.4.20: the active-stage curvature package on the local
Lyapunov domain is exactly the Chapter 5.4.15 curvature transport, after unfolding the local
owner names once. -/
theorem jacobianStoppingCurvature_onLyapunovDom_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ δDom : ℝ} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration
        D
        (gradient f)
        (dfpStoppingLyapunovDom_local h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom)
        (dfpStoppingUpdateFunction_local f)
        x0
        B0)
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x)) :
    ∀ k : ℕ, gradient f (AJ.x k) ≠ 0 →
      0 < dotProduct
        (AJ.x (k + 1) - AJ.x k)
        (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)) := by
  -- The local theorem is only a spelling adapter to the canonical stopping-aware curvature API.
  simpa [dfpStoppingLyapunovDom_local, dfpStoppingLyapunovDom,
    dfpStoppingUpdateFunction_local, dfpStoppingUpdateFunction] using
    jacobianStoppingCurvature_onLyapunovDom h AJ hcurvBall

/-- Helper for Chapter05 Theorem 5.4.20: once the local stopping-aware Jacobian witness has the
standard positivity and linear-convergence data, it transports to the Hessian-side DFP owner by
the canonical Chapter 5.4.15 bridge. -/
theorem jacobianStoppingToDfpIteration_local
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator} {xStar : Point}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction_local f) x0 B0)
    (hB0 : (operatorToMatrix B0).PosDef)
    (hCurv :
      ∀ k : ℕ, gradient f (AJ.x k) ≠ 0 →
        0 < dotProduct
          (AJ.x (k + 1) - AJ.x k)
          (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)))
    (hLinear : LinearlyConvergesTo AJ.x xStar) :
    ∃ A : DFPHessianIteration D f,
      A.x0 = x0 ∧ A.B0 = operatorToMatrix B0 ∧ LinearlyConvergesTo A xStar := by
  -- The local theorem is only a spelling adapter to the canonical Jacobian-to-DFP transport.
  simpa [dfpStoppingUpdateFunction_local, dfpStoppingUpdateFunction] using
    jacobianStoppingToDfpIteration h AJ hB0 hCurv hLinear

/-- Helper for Chapter05 Theorem 5.4.20: the theorem-local stopping-aware Jacobian small-start
witness is exactly the canonical Chapter 5.4.15 witness, after unfolding the local owner names
used by this item. -/
theorem dfpStoppingSmallStartJacobianWitness_local
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      x0 ≠ h.xStar →
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      ∃ ρ > 0, ∃ hρle : ρ ≤ h.ε, ∃ δDom > 0,
      ∃ AJ :
          JacobianQuasiNewtonIteration
            (Metric.ball h.xStar h.ε)
            (gradient f)
            (dfpStoppingLyapunovDom_local h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom)
            (dfpStoppingUpdateFunction_local f)
            x0
            (matrixToOperator B0),
          (∀ x xNext,
            x ∈ Metric.ball h.xStar ρ →
            xNext ∈ Metric.ball h.xStar ρ →
            xNext ≠ x →
            0 < dotProduct (xNext - x) (gradient f xNext - gradient f x)) ∧
          LinearlyConvergesTo AJ.x h.xStar := by
  -- The local witness is exactly the repaired Chapter 5.4.15 witness under the local names.
  simpa [dfpStoppingLyapunovDom_local, dfpStoppingLyapunovDom,
    dfpStoppingUpdateFunction_local, dfpStoppingUpdateFunction] using
    dfpStoppingSmallStartJacobianWitness D f h h_oneThird

/-- Helper for Chapter05 Theorem 5.4.20: rerun the finished 5.4.15 explicit-orbit witness with an
extra cutoff in the coupled radius, so the chosen DFP iteration carries both the one-third radius
data and a uniform small weighted-defect tube `≤ 1 / 16` on every stage. -/
theorem existsLinearlyConvergentDfpIterationWithWeightedTube_local
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      x0 ≠ h.xStar →
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      ∃ A : DFPHessianIteration D f,
        A.x0 = x0 ∧
        A.B0 = B0 ∧
        LinearlyConvergesTo A h.xStar ∧
        ∃ ρ > 0, ρ ≤ h.ε ∧
          (∀ x xNext,
            x ∈ Metric.ball h.xStar ρ →
            xNext ∈ Metric.ball h.xStar ρ →
              let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
              (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3)) ∧
          ∃ deltaTube > 0, deltaTube ≤ (1 / 16 : ℝ) ∧
            (∀ k : ℕ, A k ∈ Metric.ball h.xStar ρ ∧ A (k + 1) ∈ Metric.ball h.xStar ρ) ∧
            (∀ k : ℕ,
              matrixFrobeniusNorm
                  ((((CFC.sqrt (dfpReferenceHessian h))⁻¹) *
                      (A.B k - dfpReferenceHessian h) *
                      ((CFC.sqrt (dfpReferenceHessian h))⁻¹) : MatrixN)) ≤
                deltaTube) := by
  let DFstar : Operator := fderiv ℝ (gradient f) h.xStar
  let weightedGammaCoeff : ℝ :=
    ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ
  let Γ0 : ℝ := max weightedGammaCoeff h.γ
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    dfpGradientLocalConvergenceAssumptions h
  rcases inverseNormBoundNearReferenceJacobian (hF := hLocal) with
    ⟨ρInv, hρInv_pos, ξ, hξ_pos, hInvBound⟩
  let stageCoeff : ℝ := max (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ)) 1
  have hΓ0 : 0 ≤ Γ0 := by
    -- The witness coefficient dominates both the raw point-side and the weighted secant-side data.
    dsimp [Γ0, weightedGammaCoeff]
    exact le_max_iff.mpr (Or.inl (by positivity))
  have hGammaDom : h.γ ≤ Γ0 := by
    -- The point-side coefficient is bounded by the chosen witness constant.
    dsimp [Γ0, weightedGammaCoeff]
    exact le_max_right _ _
  have hWeightedGammaDom :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤ Γ0 := by
    -- The same constant also dominates the weighted secant coefficient.
    dsimp [Γ0, weightedGammaCoeff]
    exact le_max_left _ _
  let frobCoeff : ℝ := max (Real.sqrt (n : ℝ)) 1
  have hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff := by
    -- The stage coefficient pays the weighted-to-ambient transport once.
    dsimp [stageCoeff]
    exact le_max_left _ _
  have hStageCoeff_one : 1 ≤ stageCoeff := by
    -- The stage coefficient is at least one, so later cutoffs can be compared on the same scale.
    dsimp [stageCoeff]
    exact le_max_right _ _
  rcases dfpStoppingCommonCurvatureRadius h h_oneThird with
    ⟨ρ, hρ_pos, hρle, hOneThirdBall, hcurvBall⟩
  let δc : ℝ :=
    min (ρ / 2)
      (min (ρInv / (4 * stageCoeff))
        (min (3 / (26 * ξ * stageCoeff)) (1 / (32 * frobCoeff))))
  let δStage : ℝ := stageCoeff * δc
  have hfrobCoeff_pos : 0 < frobCoeff := by
    dsimp [frobCoeff]
    positivity
  have hδc_pos : 0 < δc := by
    -- Add the explicit Frobenius-scaled cutoff so the returned weighted tube is uniformly small.
    dsimp [δc]
    refine lt_min ?_ ?_
    · positivity
    · refine lt_min ?_ ?_
      · positivity
      · refine lt_min ?_ ?_
        · positivity
        · positivity
  have hδc_nonneg : 0 ≤ δc := le_of_lt hδc_pos
  have hδStage : δStage = stageCoeff * δc := rfl
  have hInvRadius : 2 * δStage < ρInv := by
    have hδc_le : δc ≤ ρInv / (4 * stageCoeff) := by
      dsimp [δc]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    calc
      2 * δStage = 2 * (stageCoeff * δc) := by rw [hδStage]
      _ ≤ 2 * (stageCoeff * (ρInv / (4 * stageCoeff))) := by
            gcongr
      _ = ρInv / 2 := by
            field_simp [show stageCoeff ≠ 0 by positivity]
            ring
      _ < ρInv := by nlinarith
  have hδStage_le : δStage ≤ 3 / (26 * ξ) := by
    have hδc_le : δc ≤ 3 / (26 * ξ * stageCoeff) := by
      dsimp [δc]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    calc
      δStage = stageCoeff * δc := hδStage
      _ ≤ stageCoeff * (3 / (26 * ξ * stageCoeff)) := by
            gcongr
      _ = 3 / (26 * ξ) := by
            field_simp [show stageCoeff ≠ 0 by positivity]
  rcases
      stoppingInitialPosDefCoupledSeedBridge
        (h := h)
        (Γ0 := Γ0)
        (ρ := ρ)
        (δc := δc)
        hΓ0
        hρ_pos
        hδc_pos with
    ⟨ε, hε_pos, δOp, hδOp_pos, hsmallOp⟩
  rcases dfpInitialOperatorError_of_matrixNormSmall h hδOp_pos with
    ⟨δ, hδ_pos, hδ_to_op⟩
  refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
  intro x0 B0 hx0neq hx0 hB0 hB0pos
  have hB0op : ‖matrixToOperator B0 - DFstar‖ < δOp := hδ_to_op hB0
  rcases hsmallOp (x0 := x0) (B0 := matrixToOperator B0) hx0 hB0op with
    ⟨h0coupled, _hB0inv⟩
  have h0dom :
      (x0, matrixToOperator B0) ∈
        stoppingReachablePosDefDomBridge h.xStar DFstar Γ0 ρ δc := by
    refine ⟨h0coupled, ?_⟩
    simpa using hB0pos
  let domPos : Set (Point × Operator) :=
    stoppingReachablePosDefDomBridge h.xStar DFstar Γ0 ρ δc
  let nextState :
      {p : Point × Operator // p ∈ domPos} →
        {p : Point × Operator // p ∈ domPos} := fun p ↦
          let Bnext : Operator := Classical.choose <|
            stoppingChosenOrbitStepBridge
              (h := h)
              (hρ_pos := hρ_pos)
              (hρle := hρle)
              (hOneThirdBall := hOneThirdBall)
              (hcurvBall := hcurvBall)
              (hΓ0 := hΓ0)
              (hGammaDom := hGammaDom)
              (hWeightedGammaDom := hWeightedGammaDom)
              (hTubeCoeff := hTubeCoeff)
              (hStageCoeff_one := hStageCoeff_one)
              (hδc_nonneg := hδc_nonneg)
              (hδStage := hδStage)
              (hInvRadius := hInvRadius)
              (hInvBound := hInvBound)
              (hξ_pos := hξ_pos)
              (hδStage_le := hδStage_le)
              p.2
          let hstep := Classical.choose_spec <|
            stoppingChosenOrbitStepBridge
              (h := h)
              (hρ_pos := hρ_pos)
              (hρle := hρle)
              (hOneThirdBall := hOneThirdBall)
              (hcurvBall := hcurvBall)
              (hΓ0 := hΓ0)
              (hGammaDom := hGammaDom)
              (hWeightedGammaDom := hWeightedGammaDom)
              (hTubeCoeff := hTubeCoeff)
              (hStageCoeff_one := hStageCoeff_one)
              (hδc_nonneg := hδc_nonneg)
              (hδStage := hδStage)
              (hInvRadius := hInvRadius)
              (hInvBound := hInvBound)
              (hξ_pos := hξ_pos)
              (hδStage_le := hδStage_le)
              p.2
          ⟨(quasiNewtonNextIterate (gradient f) p.1.1 p.1.2, Bnext), hstep.2.1⟩
  let orbit : ℕ → {p : Point × Operator // p ∈ domPos} :=
    Nat.rec ⟨(x0, matrixToOperator B0), h0dom⟩ fun _ p ↦ nextState p
  let x : ℕ → Point := fun k ↦ (orbit k).1.1
  let Bop : ℕ → Operator := fun k ↦ (orbit k).1.2
  let δDom : ℝ := (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) + 1) * (2 * δc)
  have hLyapSubset :
      domPos ⊆
        dfpStoppingLyapunovDom_local h.xStar DFstar ρ δDom := by
    intro p hp
    have hSmallTube :
        p ∈
          dfpStoppingLyapunovDom_local
            h.xStar
            DFstar
            ρ
            (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc)) :=
      stoppingPosDefCoupledDom_subsetLyapunovBridge
        (h := h)
        (Γ0 := Γ0)
        (ρ := ρ)
        (δc := δc)
        hΓ0
        hp.1
    refine ⟨hSmallTube.1, hSmallTube.2.trans ?_⟩
    dsimp [δDom]
    have hNormSqNonneg : 0 ≤ ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) := by positivity
    have hTwoδc_nonneg : 0 ≤ 2 * δc := by linarith
    nlinarith
  have hStepMem :
      ∀ k : ℕ,
        Bop (k + 1) ∈ dfpStoppingUpdateFunction_local f (x k) (Bop k) := by
    intro k
    change (nextState (orbit k)).1.2 ∈
      dfpStoppingUpdateFunction_local f (orbit k).1.1 (orbit k).1.2
    exact
      (Classical.choose_spec <|
        stoppingChosenOrbitStepBridge
          (h := h)
          (hρ_pos := hρ_pos)
          (hρle := hρle)
          (hOneThirdBall := hOneThirdBall)
          (hcurvBall := hcurvBall)
          (hΓ0 := hΓ0)
          (hGammaDom := hGammaDom)
          (hWeightedGammaDom := hWeightedGammaDom)
          (hTubeCoeff := hTubeCoeff)
          (hStageCoeff_one := hStageCoeff_one)
          (hδc_nonneg := hδc_nonneg)
          (hδStage := hδStage)
          (hInvRadius := hInvRadius)
          (hInvBound := hInvBound)
          (hξ_pos := hξ_pos)
          (hδStage_le := hδStage_le)
          (orbit k).2).1
  have hHalfAll :
      ∀ k : ℕ,
        ‖x (k + 1) - h.xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - h.xStar‖ := by
    intro k
    change ‖quasiNewtonNextIterate (gradient f) (orbit k).1.1 (orbit k).1.2 - h.xStar‖ ≤
      (1 / 2 : ℝ) * ‖(orbit k).1.1 - h.xStar‖
    exact
      (Classical.choose_spec <|
        stoppingChosenOrbitStepBridge
          (h := h)
          (hρ_pos := hρ_pos)
          (hρle := hρle)
          (hOneThirdBall := hOneThirdBall)
          (hcurvBall := hcurvBall)
          (hΓ0 := hΓ0)
          (hGammaDom := hGammaDom)
          (hWeightedGammaDom := hWeightedGammaDom)
          (hTubeCoeff := hTubeCoeff)
          (hStageCoeff_one := hStageCoeff_one)
          (hδc_nonneg := hδc_nonneg)
          (hδStage := hδStage)
          (hInvRadius := hInvRadius)
          (hInvBound := hInvBound)
          (hξ_pos := hξ_pos)
          (hδStage_le := hδStage_le)
          (orbit k).2).2.2
  have hDyadic :
      ∀ k : ℕ, ‖x k - h.xStar‖ ≤ ‖x0 - h.xStar‖ * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp [x, orbit]
    | succ k hk =>
        calc
          ‖x (k + 1) - h.xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - h.xStar‖ := hHalfAll k
          _ ≤ (1 / 2 : ℝ) * (‖x0 - h.xStar‖ * (1 / 2 : ℝ) ^ k) := by
                gcongr
          _ = ‖x0 - h.xStar‖ * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [pow_succ']
                ring
  let AJ :
      JacobianQuasiNewtonIteration
        (Metric.ball h.xStar h.ε)
        (gradient f)
        (dfpStoppingLyapunovDom_local h.xStar DFstar ρ δDom)
        (dfpStoppingUpdateFunction_local f)
        x0
        (matrixToOperator B0) :=
    { x := x
      B := Bop
      x_zero := rfl
      B_zero := rfl
      iterates_mem := by
        intro k
        exact Metric.ball_subset_ball hρle ((orbit k).2.1.1)
      in_dom := by
        intro k
        exact hLyapSubset (orbit k).2
      matrices_invertible := by
        intro k
        simpa using
          matrixToOperator_isInvertible_of_posDef (H := operatorToMatrix (Bop k)) (orbit k).2.2
      step_eq := by
        intro k
        change (nextState (orbit k)).1.1 =
          quasiNewtonNextIterate (gradient f) (orbit k).1.1 (orbit k).1.2
        simp [nextState]
      update_mem := hStepMem }
  have hlinear : LinearlyConvergesTo AJ.x h.xStar := by
    -- The chosen orbit contracts the point error by one half on every stage.
    exact
      linearlyConvergesTo_of_halfRate
        AJ.x
        h.xStar
        (norm_nonneg _)
        (by simpa [AJ, x] using hDyadic)
  let AJD := jacobianIteration_ofBallSubsetDomain_local h AJ
  have hCurv :
      ∀ k : ℕ, gradient f (AJD.x k) ≠ 0 →
        0 < dotProduct
          (AJD.x (k + 1) - AJD.x k)
          (gradient f (AJD.x (k + 1)) - gradient f (AJD.x k)) := by
    -- The orbit already stays on the common curvature ball, so the public curvature transport
    -- applies unchanged after promoting the domain back to `D`.
    exact jacobianStoppingCurvature_onLyapunovDom_local h AJD hcurvBall
  have hPosAll :
      ∀ k : ℕ, (operatorToMatrix (AJD.B k)).PosDef := by
    intro k
    -- The explicit orbit keeps every transported Jacobian matrix positive definite by construction.
    simpa [AJD, jacobianIteration_ofBallSubsetDomain_local] using (orbit k).2.2
  let A : DFPHessianIteration D f :=
    { x0 := x0
      B0 := B0
      x := AJD.x
      B := fun k ↦ operatorToMatrix (AJD.B k)
      g := fun k ↦ gradient f (AJD.x k)
      x_zero := AJD.x_zero
      B_zero := by simpa using congrArg operatorToMatrix AJD.B_zero
      iterates_mem := AJD.iterates_mem
      hasGradientAt := by
        intro k
        exact
          ((h.contDiffOn.contDiffAt (h.open_domain.mem_nhds (AJD.iterates_mem k))).differentiableAt
            (by norm_num)).hasGradientAt
      matrices_posDef := hPosAll
      stationaryContinuation := by
        intro k hgrad
        rcases jacobianStopping_stationary_eq (AJ := AJD) k hgrad with ⟨hx, hB⟩
        exact ⟨hx, by simpa [hB] using congrArg operatorToMatrix hB⟩
      step_eq := by
        intro k hgrad
        exact jacobianStopping_activeStep_eq (AJ := AJD) k (hPosAll k) hgrad
      secant_curvature_pos := by
        intro k hgrad
        exact hCurv k hgrad
      dfp_update := by
        intro k hgrad
        exact jacobianStopping_dfpUpdate_eq (AJ := AJD) k hgrad }
  have hlinearA : LinearlyConvergesTo A h.xStar := by
    -- The Hessian-side DFP owner has the same iterate sequence as the explicit Jacobian witness.
    simpa [A] using hlinear
  refine
    ⟨A, rfl, rfl, hlinearA, ρ, hρ_pos, hρle, hOneThirdBall, frobCoeff * (2 * δc), ?_, ?_, ?_,
      ?_⟩
  · exact mul_pos hfrobCoeff_pos (by positivity)
  · have hδc_le : δc ≤ 1 / (32 * frobCoeff) := by
      dsimp [δc]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    calc
      frobCoeff * (2 * δc) ≤ frobCoeff * (2 * (1 / (32 * frobCoeff))) := by
        gcongr
      _ = (1 / 16 : ℝ) := by
            field_simp [show frobCoeff ≠ 0 by positivity]
            ring
  · intro k
    -- The explicit orbit stays in the common curvature ball on every stage, so both consecutive
    -- iterates are available on the returned radius.
    change x k ∈ Metric.ball h.xStar ρ ∧ x (k + 1) ∈ Metric.ball h.xStar ρ
    exact ⟨(orbit k).2.1.1, (orbit (k + 1)).2.1.1⟩
  · intro k
    -- Combine the operator-norm weighted tube from the coupled budget with the fixed
    -- Frobenius/operator comparison on `MatrixN`.
    let M : MatrixN :=
      (((CFC.sqrt (dfpReferenceHessian h))⁻¹) *
        (operatorToMatrix (Bop k) - dfpReferenceHessian h) *
        ((CFC.sqrt (dfpReferenceHessian h))⁻¹) : MatrixN)
    have hbudget : dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix (Bop k) - dfpReferenceHessian h) +
        10 * Γ0 * ‖x k - h.xStar‖ ≤
      2 * δc := (orbit k).2.1.2
    have hOpTube :
        ‖M‖ ≤ 2 * δc := by
      have hTubeRaw :
          dfpSqrtWeightedMatrixNorm
              (dfpReferenceHessian h)
              (operatorToMatrix (Bop k) - dfpReferenceHessian h) ≤
            2 * δc := by
        nlinarith [hbudget, hΓ0, norm_nonneg (x k - h.xStar)]
      simpa [M, dfpSqrtWeightedMatrixNorm] using hTubeRaw
    have hFrobOp :
        matrixFrobeniusNorm M ≤ Real.sqrt (n : ℝ) * ‖M‖ := by
      simpa [matrixFrobeniusNorm] using
        matrixFrobeniusNorm_le_sqrt_cols_mul_matrixL2OperatorNorm M
    have hOpNonneg : 0 ≤ ‖M‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM M]
      exact
        (((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) M)).opNorm_nonneg
    calc
      matrixFrobeniusNorm M ≤ Real.sqrt (n : ℝ) * ‖M‖ := hFrobOp
      _ ≤ frobCoeff * ‖M‖ := by
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) hOpNonneg
      _ ≤ frobCoeff * (2 * δc) := by
            exact mul_le_mul_of_nonneg_left hOpTube (by positivity)

end Chapter05Theorem5420SmallStartWitness
