/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_13
import ReasLib.Optimization.Algorithms.TrustRegion.SteihaugCG.StepBounds

noncomputable section

-- Domain sampling for this refine pass:
-- * Primary domain: terminal-step trust-region geometry for the Chapter 6 owner
--   `SteihaugCGAlgorithm`.
-- * Inspected owner/data declarations:
--   `SteihaugCGAlgorithm.step_next_eq`,
--   `SteihaugCGAlgorithm.stepZero`,
--   `SteihaugCGAlgorithm.initialStop`,
--   `SteihaugCGAlgorithm.residualStop`,
--   `SteihaugCGAlgorithm.boundaryReturnedStep`,
--   `SteihaugCGAlgorithm.negativeCurvatureReturnedStep`,
--   and `SteihaugCGAlgorithm.quadraticModel_step_succ_eq_sub`.
-- * Core/canonical owner: `SteihaugCGAlgorithm`; primitive data is already the algorithm record
--   together with its terminal-branch fields.
-- * Source-facing layer: Theorem 6.1.14 records monotonicity and terminal-step consequences of
--   that owner.
-- * Bridge/view layer: use direct disjunctions of the existing owner branch hypotheses instead of
--   exporting a parallel terminal-case wrapper.
-- * This file therefore keeps only the source-facing Theorem 6.1.14 consequences on the
--   `SteihaugCGAlgorithm` owner surface.

section

variable {n : ℕ}

namespace SteihaugCGAlgorithm

#check @_root_.SteihaugCGAlgorithm.residualStopAt

#check @_root_.SteihaugCGAlgorithm.boundaryStopAt

#check @_root_.SteihaugCGAlgorithm.negativeCurvatureStopAt

#check @_root_.SteihaugCGAlgorithm.terminalStopAt

#check @_root_.SteihaugCGAlgorithm.initialOrTerminalStopAt

/-- Helper for Chapter06 Theorem 6.1.14: positive curvature on a continuing iteration forces the
current search direction to be nonzero. -/
private theorem searchDirection_ne_zero_of_continuing
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hContinue : A.continuingIteration j) :
    A.searchDirection j ≠ 0 := by
  -- A zero search direction would make the curvature term vanish, contradicting continuation.
  intro hZero
  have hCurvaturePos :
      0 < matrixQuadratic A.hessianApprox (A.searchDirection j) :=
    A.continuingCurvaturePos j hContinue
  have hCurvatureZero :
      matrixQuadratic A.hessianApprox (A.searchDirection j) = 0 := by
    simp [matrixQuadratic, hZero]
  linarith

/-- Helper for Chapter06 Theorem 6.1.14: at the initial continuing iterate, the residual
pairing `g₀ᵀ v₀` is strictly positive. -/
private theorem residualPairing_pos_at_zero
    (A : SteihaugCGAlgorithm n)
    (hContinue : A.continuingIteration 0) :
    0 < A.residualPairing 0 := by
  -- Step `0` has `d₀ = -v₀`, so positive curvature forces `v₀ ≠ 0`.
  have hDirectionNe : A.searchDirection 0 ≠ 0 :=
    searchDirection_ne_zero_of_continuing A hContinue
  have hPreconditionedNe : (A.preconditionedGradient 0).ofLp ≠ 0 := by
    intro hZero
    have hPreconditionedZero : A.preconditionedGradient 0 = 0 := by
      simpa using hZero
    apply hDirectionNe
    rw [A.searchDirectionZero, hPreconditionedZero]
    simp
  have hBridge :
      A.weightMatrix.mulVec (A.preconditionedGradient 0).ofLp = (A.gradient 0).ofLp := by
    -- The owner stores `v₀ = W⁻¹ g₀`, so one multiplication by `W` recovers `g₀`.
    rw [A.preconditionedGradientZero, A.gradientZero]
    simp [Matrix.mulVec_mulVec, A.weightMatrixMulInv, Matrix.one_mulVec]
  have hPositive :
      0 <
        dotProduct (A.preconditionedGradient 0).ofLp
          (A.weightMatrix.mulVec (A.preconditionedGradient 0).ofLp) :=
    A.weightMatrixPosDef.dotProduct_mulVec_pos hPreconditionedNe
  -- Rewrite the positive-definite form back into the residual pairing.
  calc
    0 <
        dotProduct (A.preconditionedGradient 0).ofLp
          (A.weightMatrix.mulVec (A.preconditionedGradient 0).ofLp) := hPositive
    _ = A.residualPairing 0 := by
        rw [hBridge]
        simp [SteihaugCGAlgorithm.residualPairing, steihaugResidualPairingAt,
          steihaugResidualPairing, dotProduct_comm]

/-- Helper for Chapter06 Theorem 6.1.14: every continuing iterate carries a strictly positive
residual pairing `g_jᵀ v_j`. -/
private theorem residualPairing_pos_of_continuing
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    0 < A.residualPairing j := by
  cases j with
  | zero =>
      -- The first continuing iterate is handled directly from `d₀ = -v₀`.
      exact residualPairing_pos_at_zero A hContinue
  | succ j =>
      -- For later iterates, the residual lower bound at the previous step gives positivity.
      have hContinueZero : A.continuingIteration 0 :=
        hHistory 0 (Nat.succ_pos j)
      have hResidualZeroPos : 0 < A.residualPairing 0 :=
        residualPairing_pos_at_zero A hContinueZero
      have hInitialNormPos : 0 < A.initialResidualNorm := by
        have hInitialSqrtPos : 0 < Real.sqrt (A.residualPairing 0) :=
          Real.sqrt_pos.2 hResidualZeroPos
        simpa [SteihaugCGAlgorithm.initialResidualNorm, steihaugInitialResidualNorm,
          SteihaugCGAlgorithm.residualNorm, steihaugResidualNormAt, steihaugResidualNorm,
          SteihaugCGAlgorithm.residualPairing, steihaugResidualPairingAt] using hInitialSqrtPos
      have hThresholdPos : 0 < A.residualThreshold := by
        -- The trust-region tolerance is `ε > 0` times the strictly positive initial norm.
        simpa [SteihaugCGAlgorithm.residualThreshold, steihaugResidualThreshold] using
          mul_pos A.epsilonPos hInitialNormPos
      have hResidualNormPos : 0 < A.residualNorm (j + 1) :=
        lt_of_lt_of_le hThresholdPos (hResidual j (Nat.lt_succ_self j))
      have hSqrtPos : 0 < Real.sqrt (A.residualPairing (j + 1)) := by
        simpa [SteihaugCGAlgorithm.residualNorm, steihaugResidualNormAt, steihaugResidualNorm,
          SteihaugCGAlgorithm.residualPairing, steihaugResidualPairingAt]
          using hResidualNormPos
      simpa using (Real.sqrt_pos.1 hSqrtPos)

/-- Helper for Chapter06 Theorem 6.1.14: the Step `2` coefficient `α_j` is strictly positive on
every continuing iteration. -/
private theorem alpha_pos_of_continuing
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    0 < A.α j := by
  -- The owner formula for `α_j` has a positive numerator and denominator.
  rw [A.alphaUpdate j hContinue]
  exact div_pos
    (residualPairing_pos_of_continuing A hHistory hInterior hResidual hContinue)
    (A.continuingCurvaturePos j hContinue)

/-- Helper for Chapter06 Theorem 6.1.14: every iterate reached through a continuing history is
the sum of the previous Steihaug-CG step updates. -/
private theorem step_eq_sum_searchDirections
    (A : SteihaugCGAlgorithm n) (j : ℕ)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k) :
    A.step j = Finset.sum (Finset.range j) (fun k ↦ A.α k • A.searchDirection k) := by
  induction j with
  | zero =>
      -- The initial iterate is the empty sum because `s₀ = 0`.
      simp [A.stepZero]
  | succ j ih =>
      have hContinue : A.continuingIteration j := hHistory j (Nat.lt_succ_self j)
      have ih' := ih (fun k hk => hHistory k (Nat.lt_trans hk (Nat.lt_succ_self j)))
      -- Append the current `α_j d_j` update to the previous partial sum.
      calc
        A.step (j + 1) = A.step j + A.α j • A.searchDirection j := by
          rw [A.step_next_eq hContinue]
        _ = Finset.sum (Finset.range j) (fun k ↦ A.α k • A.searchDirection k) +
              A.α j • A.searchDirection j := by
          rw [ih']
        _ = Finset.sum (Finset.range (j + 1)) (fun k ↦ A.α k • A.searchDirection k) := by
          rw [Finset.sum_range_succ]

/-- Helper for Chapter06 Theorem 6.1.14: the mixed weighted pairing `s_jᵀ W d_j` is
nonnegative along the continuing Steihaug-CG history. -/
private theorem step_searchDirection_weightMatrix_nonneg
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hSymm : A.hessianApprox.IsSymm)
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ)
    (hResidual : ∀ k : ℕ, k < j → A.residualThreshold ≤ A.residualNorm (k + 1))
    (hContinue : A.continuingIteration j) :
    0 ≤ dotProduct (A.step j) (A.weightMatrix.mulVec (A.searchDirection j)) := by
  cases j with
  | zero =>
      -- The initial step is zero, so the mixed pairing vanishes.
      simp [A.stepZero]
  | succ j =>
      have hResidualPos :
          0 < A.residualPairing (j + 1) :=
        residualPairing_pos_of_continuing A hHistory hInterior hResidual hContinue
      have hStepSumOfLp :
          (A.step (j + 1)).ofLp =
            Finset.sum (Finset.range (j + 1))
              (fun k ↦ (A.α k • A.searchDirection k).ofLp) := by
        simpa using congrArg WithLp.ofLp
          (step_eq_sum_searchDirections A (j + 1) hHistory)
      change
        0 ≤
          (A.step (j + 1)).ofLp ⬝ᵥ
            Matrix.mulVec A.weightMatrix (A.searchDirection (j + 1)).ofLp
      rw [hStepSumOfLp, sum_dotProduct]
      -- Expand `s_(j+1)` as a sum of previous directions and prove each term is nonnegative.
      refine Finset.sum_nonneg ?_
      intro k hk
      have hklt : k < j + 1 := Finset.mem_range.mp hk
      have hContinueK : A.continuingIteration k := hHistory k hklt
      have hHistoryK : ∀ t : ℕ, t < k → A.continuingIteration t := fun t ht =>
        hHistory t (Nat.lt_trans ht hklt)
      have hInteriorK : ∀ t : ℕ, t < k → ‖A.step (t + 1)‖_A.weightMatrix < A.Δ := fun t ht =>
        hInterior t (Nat.lt_trans ht hklt)
      have hResidualK : ∀ t : ℕ, t < k → A.residualThreshold ≤ A.residualNorm (t + 1) := fun t ht =>
        hResidual t (Nat.lt_trans ht hklt)
      have hAlphaPosK : 0 < A.α k :=
        alpha_pos_of_continuing A hHistoryK hInteriorK hResidualK hContinueK
      have hResidualPosK : 0 < A.residualPairing k :=
        residualPairing_pos_of_continuing A hHistoryK hInteriorK hResidualK hContinueK
      have hSelfPos :
          0 <
            dotProduct (A.searchDirection k).ofLp
              (A.weightMatrix.mulVec (A.searchDirection k).ofLp) :=
        A.weightMatrixPosDef.dotProduct_mulVec_pos
          (by simpa using searchDirection_ne_zero_of_continuing A hContinueK)
      have hRatio :
          dotProduct (A.searchDirection k) (A.weightMatrix.mulVec (A.searchDirection (j + 1))) =
            (A.residualPairing (j + 1) / A.residualPairing k) *
              dotProduct (A.searchDirection k) (A.weightMatrix.mulVec (A.searchDirection k)) :=
        A.searchDirection_weightMatrix_eq_ratio hSymm (Nat.le_of_lt hklt) hHistory hInterior
          hResidual (ne_of_gt (A.continuingCurvaturePos k hContinueK))
      have hTermEq :
          (A.α k • A.searchDirection k).ofLp ⬝ᵥ
              Matrix.mulVec A.weightMatrix (A.searchDirection (j + 1)).ofLp =
            A.α k *
              ((A.searchDirection k).ofLp ⬝ᵥ
                Matrix.mulVec A.weightMatrix (A.searchDirection (j + 1)).ofLp) := by
        simp [smul_dotProduct, smul_eq_mul]
      -- Each summand is `α_k` times a positive ratio times a positive self-pairing.
      rw [hTermEq, hRatio]
      exact mul_nonneg hAlphaPosK.le <|
        mul_nonneg (div_pos hResidualPos hResidualPosK).le hSelfPos.le

#check @_root_.SteihaugCGAlgorithm.quadraticModel_step_succ_lt

#check @_root_.SteihaugCGAlgorithm.weightedNorm_step_zero

/-- Helper for Chapter06 Theorem 6.1.14: the iterate reached after a continuing history remains
strictly inside the trust-region radius recorded by that history. -/
private theorem step_lt_radius_of_history
    (A : SteihaugCGAlgorithm n) {j : ℕ}
    (hHistory : ∀ k : ℕ, k < j → A.continuingIteration k)
    (hInterior : ∀ k : ℕ, k < j → ‖A.step (k + 1)‖_A.weightMatrix < A.Δ) :
    ‖A.step j‖_A.weightMatrix < A.Δ := by
  cases j with
  | zero =>
      -- The initial step has zero weighted norm, and the trust-region radius is positive.
      exact A.weightedNorm_step_zero.trans_lt A.radiusPos

  | succ j =>
      -- Later iterates use the stored interior history at the predecessor.
      exact hInterior j (Nat.lt_succ_self j)

#check @_root_.SteihaugCGAlgorithm.weightedNorm_step_succ_lt

#check @_root_.SteihaugCGAlgorithm.step_lt_returned_and_le_radius_of_residualStop

#check @_root_.SteihaugCGAlgorithm.step_lt_returned_and_eq_radius_of_boundary

#check @_root_.SteihaugCGAlgorithm.step_lt_returned_and_eq_radius_of_negativeCurvature

#check @_root_.SteihaugCGAlgorithm.weightedNorm_step_lt_returnedStep

#check @_root_.SteihaugCGAlgorithm.returnedStep_le_radius_of_initialStop

#check @_root_.SteihaugCGAlgorithm.returnedStep_le_radius

end SteihaugCGAlgorithm

end
