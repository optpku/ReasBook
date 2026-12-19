/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Order.Filter.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_10
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_3
import SunYuanOptimizationTheoryMethods.Chapter07.Algorithm_7_3_9
import SunYuanOptimizationTheoryMethods.Chapter07.Notation_7_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_4
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2

noncomputable section

open Filter Matrix
open scoped Matrix.Norms.Frobenius Matrix.Norms.L2Operator
open scoped LeastSquares

section

variable {m n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

-- Local instance justification (classical decidability): the flattened retry-stage state machine
-- branches on stopping and retry predicates coming from real inequalities, and the file needs
-- those propositions to be decidable inside local recursive definitions.
attribute [local instance] Classical.propDecidable

-- Domain sampling for this theorem file:
-- * primary domain: exact-stopping trust-region Levenberg-Marquardt asymptotics for nonlinear
--   least-squares on Euclidean spaces;
-- * sampled owner declarations in the minimal Chapter 7 closure:
--   `TrustRegionLevenbergMarquardtAlgorithm`,
--   `leastSquaresGradient`,
--   `gaussNewtonNormalMatrix`,
--   `nonlinearLeastSquaresObjective`,
--   `initialSublevelSet`,
--   `hessianMatrixAt`;
-- * source/core/bridge triage:
--   - source-facing owner here: the exact-stopping/stuttering infinite-run reading used by the
--     source convergence statement;
--   - core/canonical owners reused here: the Chapter 7 trust-region algorithm owner from
--     `Algorithm_7_3_9`, the Chapter 7 least-squares gradient owner `leastSquaresGradient`,
--     the canonical Gauss-Newton normal-matrix owner `gaussNewtonNormalMatrix`, and the
--     canonical least-squares initial sublevel-set owner `initialSublevelSet`.

namespace TrustRegionLevenbergMarquardtAlgorithm

/-- A source-faithful exact-stopping trust-region Levenberg-Marquardt run is a Chapter 7
trust-region Levenberg-Marquardt algorithm with zero stopping tolerance and stationary
continuation after the stopping test fires. The iterate, radius, and trial-step data stay owned
by `TrustRegionLevenbergMarquardtAlgorithm`; this predicate adds only the theorem-level source
semantics used by the convergence statement. -/
structure IsExactStoppingRun
    {r : Point → ResidualVector} {J : Point → JacobianMatrix}
    (A : TrustRegionLevenbergMarquardtAlgorithm r J) : Prop where
  epsilon_eq_zero : A.ε = 0
  stationaryContinuation (k : ℕ) : A.terminatedAt k → A (k + 1) = A k

attribute [simp] IsExactStoppingRun.epsilon_eq_zero

namespace IsExactStoppingRun

/-- After the stopping test fires, an exact-stopping trust-region Levenberg-Marquardt run stays
at the same iterate. -/
theorem x_eq_succ_of_terminatedAt
    {r : Point → ResidualVector} {J : Point → JacobianMatrix}
    {A : TrustRegionLevenbergMarquardtAlgorithm r J} (hA : A.IsExactStoppingRun) {k : ℕ}
    (hk : A.terminatedAt k) :
    A (k + 1) = A k :=
  hA.stationaryContinuation k hk

end IsExactStoppingRun

end TrustRegionLevenbergMarquardtAlgorithm

/-- Helper for Chapter07 Theorem 7.3.10: every active accepted Levenberg-Marquardt step decreases
the nonlinear least-squares objective, while terminated stages keep the iterate fixed. -/
private theorem runObjective_nonincrease
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun) :
    ∀ k : ℕ,
      nonlinearLeastSquaresObjective r (run (k + 1)) ≤ nonlinearLeastSquaresObjective r (run k) := by
  intro k
  by_cases hk : run.activeAt k
  · -- The accepted retry has positive ratio and positive predicted reduction, so the actual
    -- reduction is positive and the objective drops.
    have hRatioPos :
        0 <
          (run.subproblem k (run.acceptIndex k) hk (le_rfl)).reductionRatio
            (run k) (nonlinearLeastSquaresObjective r) (run.step k (run.acceptIndex k)) := by
      exact lt_of_lt_of_le run.eta1_pos (run.accepted_ratio_ge_eta1 k hk)
    have hPredPos :
        0 <
          (run.subproblem k (run.acceptIndex k) hk (le_rfl)).predictedReduction
            (run.step k (run.acceptIndex k)) :=
      run.predictedReduction_pos_of_activeAt k (run.acceptIndex k) hk le_rfl
    have hAredPos :
        0 <
          TrustRegionSubproblem.actualReduction
            (run k) (nonlinearLeastSquaresObjective r) (run.step k (run.acceptIndex k)) := by
      rw [(run.subproblem k (run.acceptIndex k) hk (le_rfl)).reductionRatio_eq
          (run k) (nonlinearLeastSquaresObjective r) (run.step k (run.acceptIndex k))] at hRatioPos
      exact (div_pos_iff_of_pos_right hPredPos).mp hRatioPos
    have hAredEq :
        TrustRegionSubproblem.actualReduction
            (run k) (nonlinearLeastSquaresObjective r) (run.step k (run.acceptIndex k)) =
          nonlinearLeastSquaresObjective r (run k) -
            nonlinearLeastSquaresObjective r (run (k + 1)) := by
      rw [TrustRegionSubproblem.actualReduction_eq_sub, run.iterate_update k hk]
    have hDrop :
        0 <
          nonlinearLeastSquaresObjective r (run k) -
            nonlinearLeastSquaresObjective r (run (k + 1)) := by
      simpa [hAredEq] using hAredPos
    linarith
  · -- Exact stopping turns every inactive stage into a stationary continuation.
    have hkTerm : run.terminatedAt k := by
      rw [TrustRegionLevenbergMarquardtAlgorithm.terminatedAt,
        TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff, hRun.epsilon_eq_zero] at *
      exact le_of_not_gt hk
    rw [hRun.x_eq_succ_of_terminatedAt hkTerm]

/-- Helper for Chapter07 Theorem 7.3.10: every iterate of an exact-stopping run stays in the
initial least-squares sublevel set. -/
private theorem run_mem_initialSublevelSet
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun) (k : ℕ) :
    run k ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0 := by
  -- Convert the one-step decrease lemma into an antitone objective sequence.
  have hAntitone :
      Antitone (fun j : ℕ ↦ nonlinearLeastSquaresObjective r (run j)) :=
    antitone_nat_of_succ_le (runObjective_nonincrease r run hRun)
  rw [mem_initialSublevelSet]
  simpa [run.x_zero] using hAntitone (Nat.zero_le k)

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage run spends
`acceptIndex k + 1` stages on active outer iteration `k`, and only one stage on a terminated
outer iteration. -/
private def retryBlockLength
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k : ℕ) : ℕ :=
  if run.activeAt k then run.acceptIndex k + 1 else 1

/-- Helper for Chapter07 Theorem 7.3.10: `outerStage k` is the starting stage of the flattened
retry block attached to outer iteration `k`. -/
private def outerStage
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) : ℕ → ℕ
  | 0 => 0
  | k + 1 => outerStage run k + retryBlockLength run k

/-- Helper for Chapter07 Theorem 7.3.10: `retryStageData l = (k,j)` records which outer
iteration and which retry index the flattened stage `l` represents. -/
private def retryStageData
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | l + 1 =>
      let stage := retryStageData run l
      if hk : run.activeAt stage.1 then
        if hj : stage.2 < run.acceptIndex stage.1 then
          (stage.1, stage.2 + 1)
        else
          (stage.1 + 1, 0)
      else
        (stage.1 + 1, 0)

/-- Helper for Chapter07 Theorem 7.3.10: the outer index carried by a flattened retry stage. -/
private def retryStageOuter
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) : ℕ :=
  (retryStageData run l).1

/-- Helper for Chapter07 Theorem 7.3.10: the retry index carried by a flattened retry stage. -/
private def retryStageInner
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) : ℕ :=
  (retryStageData run l).2

/-- Helper for Chapter07 Theorem 7.3.10: the flattened Chapter 6 gradient field samples the
least-squares gradient at the outer iterate attached to the current retry stage. -/
private def retryStageGradient
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) : Point :=
  g[r](run (retryStageOuter run l))

/-- Helper for Chapter07 Theorem 7.3.10: the flattened Chapter 6 step radius is the retry radius
on active stages and the outer radius on terminated stages. -/
private def retryStageRadius
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) : ℝ :=
  if hk : run.activeAt (retryStageOuter run l) then
    run.trialRadius (retryStageOuter run l) (retryStageInner run l)
  else
    run.Δ (retryStageOuter run l)

/-- Helper for Chapter07 Theorem 7.3.10: the flattened Chapter 6 step is the recorded retry step
on active stages and the zero step on terminated stages. -/
private def retryStageStep
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) : Point :=
  if hk : run.activeAt (retryStageOuter run l) then
    run.step (retryStageOuter run l) (retryStageInner run l)
  else
    0

/-- Helper for Chapter07 Theorem 7.3.10: every active flattened retry stage uses a retry index
that is valid for the current outer iteration. -/
private theorem retryStageInner_le_acceptIndex_of_active
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) :
    ∀ l : ℕ,
      run.activeAt (retryStageOuter run l) →
        retryStageInner run l ≤ run.acceptIndex (retryStageOuter run l)
  | 0 => by
      intro hActive
      simp [retryStageOuter, retryStageInner, retryStageData]
  | l + 1 => by
      intro hActive
      -- Unfold one retry-stage transition and inspect the branch that produced the new state.
      cases hStage : retryStageData run l with
      | mk k j =>
          simp [retryStageOuter, retryStageInner, retryStageData, hStage] at hActive ⊢
          split_ifs at hActive ⊢ with hk hj
          · exact Nat.succ_le_of_lt hj
          · simp
          · simp

/-- Helper for Chapter07 Theorem 7.3.10: the flattened Chapter 6 ratio is the retry-stage
actual-to-predicted reduction ratio on active stages; the inactive value is irrelevant. -/
private def retryStageRatio
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) : ℝ :=
  if hk : run.activeAt (retryStageOuter run l) then
    (run.subproblem
        (retryStageOuter run l)
        (retryStageInner run l)
        hk
        (retryStageInner_le_acceptIndex_of_active run l hk)).reductionRatio
      (run (retryStageOuter run l))
      (nonlinearLeastSquaresObjective r)
      (run.step (retryStageOuter run l) (retryStageInner run l))
  else
    run.η1

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage recursion starts every outer
iteration at retry index `0`. -/
private theorem retryStageData_at_outerStage
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) :
    ∀ k : ℕ, retryStageData run (outerStage run k) = (k, 0)
  | 0 => by
      rfl
  | k + 1 => by
      have hStart : retryStageData run (outerStage run k) = (k, 0) :=
        retryStageData_at_outerStage run k
      by_cases hk : run.activeAt k
      · have hAdvance :
          ∀ j : ℕ, j ≤ run.acceptIndex k →
            retryStageData run (outerStage run k + j) = (k, j) := by
          intro j hj
          induction j with
          | zero =>
              simpa using hStart
          | succ j ih =>
              have hj' : j ≤ run.acceptIndex k := Nat.le_of_succ_le hj
              have hPrev : retryStageData run (outerStage run k + j) = (k, j) := ih hj'
              have hjlt : j < run.acceptIndex k := Nat.lt_of_succ_le hj
              have hStep :
                  retryStageData run ((outerStage run k + j) + 1) = (k, j + 1) := by
                rw [retryStageData, hPrev]
                simp [hk, hjlt]
              simpa [Nat.add_assoc] using hStep
        have hAccepted :
            retryStageData run (outerStage run k + run.acceptIndex k) =
              (k, run.acceptIndex k) :=
          hAdvance (run.acceptIndex k) le_rfl
        have hNext :
            retryStageData run ((outerStage run k + run.acceptIndex k) + 1) = (k + 1, 0) := by
          rw [retryStageData, hAccepted]
          simp [hk]
        simpa [outerStage, retryBlockLength, hk, Nat.add_assoc] using hNext
      · have hNext :
          retryStageData run (outerStage run k + 1) = (k + 1, 0) := by
          rw [retryStageData, hStart]
          simp [hk]
        simpa [outerStage, retryBlockLength, hk, Nat.add_assoc] using hNext

/-- Helper for Chapter07 Theorem 7.3.10: the starting-stage selector for the flattened retry run
is strictly increasing. -/
private theorem outerStage_strictMono
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) :
    StrictMono (outerStage run) := by
  refine strictMono_nat_of_lt_succ ?_
  intro k
  have hPos : 0 < retryBlockLength run k := by
    by_cases hk : run.activeAt k
    · simpa [retryBlockLength, hk] using Nat.succ_pos (run.acceptIndex k)
    · simp [retryBlockLength, hk]
  rw [outerStage]
  exact Nat.lt_add_of_pos_right hPos

/-- Helper for Chapter07 Theorem 7.3.10: sampling the flattened retry-stage gradient at the
start of outer iteration `k` recovers `g[r](run k)`. -/
private theorem outerStage_gradient_eq
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k : ℕ) :
    retryStageGradient r run (outerStage run k) = g[r](run k) := by
  -- The start-stage lemma identifies the outer index carried by `outerStage k`.
  simpa [retryStageGradient, retryStageOuter, retryStageData_at_outerStage run k]

/-- Helper for Chapter07 Theorem 7.3.10: along the LM run, the objective gradient is exactly the
Gauss-Newton gradient `g[r](run k)`. -/
private theorem objectiveGradient_eq_gaussNewtonAlongRun
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hCr : ContDiff ℝ 1 r) (k : ℕ) :
    gradient (nonlinearLeastSquaresObjective r) (run k) = g[r](run k) := by
  -- Specialize the existing Chapter 7 gradient identity to the iterate `run k`.
  have hDiff : DifferentiableAt ℝ r (run k) :=
    (hCr.contDiffAt (x := run k)).differentiableAt (by norm_num)
  simpa using leastSquaresObjective_gradient_eq (r := r) (x := run k) hDiff

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage run starts from the original
outer iterate `x₀`. -/
private theorem retryStage_x_zero
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) :
    run (retryStageOuter run 0) = run.x0 := by
  -- Stage `0` is the first outer iterate.
  simpa [retryStageOuter, retryStageData] using run.x_zero

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage radius at stage `0` is the
original trust-region radius `Δ₀`. -/
private theorem retryStage_delta_zero
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r)) :
    retryStageRadius run 0 = run.Δ0 := by
  by_cases hk : run.activeAt 0
  · -- On an active initial stage, the retry radius starts at the outer radius `Δ 0`.
    simpa [retryStageRadius, retryStageOuter, retryStageInner, retryStageData, hk,
      run.trialRadius_initial 0 hk, run.delta_zero]
  · -- On an inactive initial stage, the flattened radius is already the stored outer radius.
    simpa [retryStageRadius, retryStageOuter, retryStageInner, retryStageData, hk, run.delta_zero]
      using run.delta_zero

/-- Helper for Chapter07 Theorem 7.3.10: the flattened stage is active exactly when its sampled
outer iterate is active for the source Levenberg-Marquardt run. -/
private theorem retryStageActive_iff
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) :
    run.activeAt (retryStageOuter run l) ↔ run.ε < ‖retryStageGradient r run l‖ := by
  -- Unfold both owners to the common gradient norm `‖J(x)ᵀ r(x)‖`.
  rw [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff]
  simp [retryStageGradient, trustRegionLevenbergMarquardtGradientNorm,
    trustRegionLevenbergMarquardtGradient, leastSquaresGradient]

/-- Helper for Chapter07 Theorem 7.3.10: every flattened retry-stage radius stays in the source
interval `(0, Δ̄]`. -/
private theorem retryStage_delta_mem
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) :
    retryStageRadius run l ∈ Set.Ioc (0 : ℝ) run.ΔBar := by
  by_cases hk : run.activeAt (retryStageOuter run l)
  · simpa [retryStageRadius, hk] using run.attempt_radius_mem
      (retryStageOuter run l)
      (retryStageInner run l)
      hk
      (retryStageInner_le_acceptIndex_of_active run l hk)
  · simpa [retryStageRadius, hk] using run.delta_mem (retryStageOuter run l)

/-- Helper for Chapter07 Theorem 7.3.10: the flattened Chapter 6 gradient owner really is the
gradient of the nonlinear least-squares objective at the current retry-stage iterate. -/
private theorem retryStage_hasGradientAt
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (l : ℕ) :
    HasGradientAt
      (nonlinearLeastSquaresObjective r)
      (retryStageGradient r run l)
      (run (retryStageOuter run l)) := by
  -- Rewrite the target gradient to the canonical `gradient` owner and then use `C² ⇒ C¹`.
  have hObjC1 :
      ContDiffAt ℝ 1 (nonlinearLeastSquaresObjective r) (run (retryStageOuter run l)) :=
    (hC2.contDiffAt (x := run (retryStageOuter run l))).of_le (by norm_num)
  have hObjDiff :
      DifferentiableAt ℝ (nonlinearLeastSquaresObjective r) (run (retryStageOuter run l)) :=
    hObjC1.differentiableAt (by norm_num)
  have hResidualC1 :
      ContDiffAt ℝ 1 r (run (retryStageOuter run l)) :=
    (hCr.contDiffAt (x := run (retryStageOuter run l))).of_le (by norm_num)
  have hResidualDiff :
      DifferentiableAt ℝ r (run (retryStageOuter run l)) :=
    hResidualC1.differentiableAt (by norm_num)
  rw [show retryStageGradient r run l =
      gradient (nonlinearLeastSquaresObjective r) (run (retryStageOuter run l)) by
        symm
        exact leastSquaresObjective_gradient_eq
          (r := r) (x := run (retryStageOuter run l)) hResidualDiff]
  exact hObjDiff.hasGradientAt

/-- Helper for Chapter07 Theorem 7.3.10: every flattened Chapter 6 Hessian model is the symmetric
Gauss-Newton normal matrix `J(x)ᵀ J(x)`. -/
private theorem retryStage_matrix_symm
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ) :
    (gaussNewtonNormalMatrix r (run (retryStageOuter run l))).IsSymm := by
  -- The Gram matrix `Jᵀ J` is symmetric entrywise.
  ext i j
  simp [gaussNewtonNormalMatrix_eq, Matrix.mul_apply, mul_comm]

/-- Helper for Chapter07 Theorem 7.3.10: on an active flattened stage, the packaged Chapter 6
subproblem is exactly the Chapter 7 retry-stage subproblem. -/
private theorem retryStage_subproblem_eq
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hk : run.activeAt (retryStageOuter run l)) :
    ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
       gradient := retryStageGradient r run l
       hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
       hessianApprox_symm := retryStage_matrix_symm r run l
       radius := retryStageRadius run l
       radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n) =
      run.subproblem
        (retryStageOuter run l)
        (retryStageInner run l)
        hk
        (retryStageInner_le_acceptIndex_of_active run l hk) := by
  -- Route correction: normalize the single-stage owner first, then compare the structure fields
  -- directly instead of unfolding the whole Chapter 6 package in later theorems.
  rw [TrustRegionLevenbergMarquardtAlgorithm.subproblem, leastSquaresTrustRegionSubproblem]
  congr 1 <;> simp [retryStageGradient, retryStageRadius, hk,
    nonlinearLeastSquaresObjective_eq_half_norm_sq, gaussNewtonNormalMatrix_eq,
    trustRegionLevenbergMarquardtGradient, leastSquaresGradient]

/-- Helper for Chapter07 Theorem 7.3.10: on an active flattened stage, the Chapter 6
approximate-solution predicate is exactly the stored retry-stage approximate-solution predicate. -/
private theorem retryStage_step_isApproximateSolution
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hActive :
      run.ε < ‖retryStageGradient r run l‖) :
    TrustRegionSubproblem.isApproximateSolution
    ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
       gradient := retryStageGradient r run l
       hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
       hessianApprox_symm := retryStage_matrix_symm r run l
       radius := retryStageRadius run l
       radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n)
      run.β₂
      (retryStageStep run l) := by
  let hk : run.activeAt (retryStageOuter run l) := (retryStageActive_iff r run l).2 hActive
  let hj : retryStageInner run l ≤ run.acceptIndex (retryStageOuter run l) :=
    retryStageInner_le_acceptIndex_of_active run l hk
  -- Rewrite both owners to the Chapter 7 active-attempt predicate and reuse the stored Step-3 fact.
  rw [retryStage_subproblem_eq r run l hk]
  simpa [retryStageStep, hk] using
    run.step_isApproximateSolution_of_activeAt
      (retryStageOuter run l)
      (retryStageInner run l)
      hk
      hj

/-- Helper for Chapter07 Theorem 7.3.10: on an active flattened stage, the stored ratio is the
canonical Chapter 6 reduction ratio of the packaged retry-stage subproblem. -/
private theorem retryStage_ratio_eq
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hActive :
      run.ε < ‖retryStageGradient r run l‖) :
    retryStageRatio r run l =
      TrustRegionSubproblem.reductionRatio
      ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
         gradient := retryStageGradient r run l
         hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
         hessianApprox_symm := retryStage_matrix_symm r run l
         radius := retryStageRadius run l
         radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n)
        (run (retryStageOuter run l))
        (nonlinearLeastSquaresObjective r)
        (retryStageStep run l) := by
  let hk : run.activeAt (retryStageOuter run l) := (retryStageActive_iff r run l).2 hActive
  unfold retryStageRatio
  rw [dif_pos hk, retryStageStep, dif_pos hk]
  rw [← retryStage_subproblem_eq r run l hk]

/-- Helper for Chapter07 Theorem 7.3.10: a rejected flattened retry stage advances only the retry
counter, keeps the outer iterate fixed, and shrinks the next retry radius by `γ₁`. -/
private theorem retryStageSucc_spec_of_rejected
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hk : run.activeAt (retryStageOuter run l))
    (hj : retryStageInner run l < run.acceptIndex (retryStageOuter run l)) :
    retryStageData run (l + 1) = (retryStageOuter run l, retryStageInner run l + 1) ∧
      run (retryStageOuter run (l + 1)) = run (retryStageOuter run l) ∧
      retryStageRadius run (l + 1) = run.γ1 * retryStageRadius run l := by
  -- Unfold one transition of the stage machine and stay in the rejected branch throughout.
  cases hStage : retryStageData run l with
  | mk k j =>
      have hk' : run.activeAt k := by
        simpa [retryStageOuter, hStage] using hk
      have hkRaw :
          run.ε < trustRegionLevenbergMarquardtGradientNorm r (residualJacobianMatrix r) (run k) := by
        simpa [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff] using hk'
      have hj' : j < run.acceptIndex k := by
        simpa [retryStageOuter, retryStageInner, hStage] using hj
      have hNext :
          retryStageData run (l + 1) = (k, j + 1) := by
        rw [retryStageData, hStage]
        simp [hk', hj']
      have hRadiusNow : retryStageRadius run l = run.trialRadius k j := by
        simpa [retryStageRadius, retryStageOuter, retryStageInner, hStage, hk']
      have hRadiusNext : retryStageRadius run (l + 1) = run.trialRadius k (j + 1) := by
        simpa [retryStageRadius, retryStageOuter, retryStageInner, hNext, hk']
      refine ⟨?_, ?_, ?_⟩
      · simpa [retryStageOuter, retryStageInner, hStage] using hNext
      · simpa [retryStageOuter, hNext, hStage]
      · calc
          retryStageRadius run (l + 1) = run.trialRadius k (j + 1) := hRadiusNext
          _ = run.γ1 * run.trialRadius k j := run.rejected_radius_update k j hkRaw hj'
          _ = run.γ1 * retryStageRadius run l := by rw [hRadiusNow]

/-- Helper for Chapter07 Theorem 7.3.10: an accepted flattened retry stage starts the next outer
iteration, applies the accepted step, and re-centers the next stage radius at `Δ_(k+1)`. -/
private theorem retryStageSucc_spec_of_accepted
    {r : Point → ResidualVector}
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hk : run.activeAt (retryStageOuter run l))
    (hj : retryStageInner run l = run.acceptIndex (retryStageOuter run l)) :
    retryStageData run (l + 1) = (retryStageOuter run l + 1, 0) ∧
      run (retryStageOuter run (l + 1)) =
        run (retryStageOuter run l) + retryStageStep run l ∧
      retryStageRadius run (l + 1) = run.Δ (retryStageOuter run l + 1) := by
  -- Unfold one transition of the stage machine and stay in the accepted branch throughout.
  cases hStage : retryStageData run l with
  | mk k j =>
      have hk' : run.activeAt k := by
        simpa [retryStageOuter, hStage] using hk
      have hkRaw :
          run.ε < trustRegionLevenbergMarquardtGradientNorm r (residualJacobianMatrix r) (run k) := by
        simpa [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff] using hk'
      have hj' : j = run.acceptIndex k := by
        simpa [retryStageOuter, retryStageInner, hStage] using hj
      have hjNotLt : ¬ j < run.acceptIndex k := by
        simpa [hj']
      have hNext :
          retryStageData run (l + 1) = (k + 1, 0) := by
        rw [retryStageData, hStage]
        simp [hk', hjNotLt]
      have hRadiusNext : retryStageRadius run (l + 1) = run.Δ (k + 1) := by
        by_cases hkNext : run.activeAt (k + 1)
        have hkNextRaw :
            run.ε < trustRegionLevenbergMarquardtGradientNorm r (residualJacobianMatrix r) (run (k + 1)) := by
          simpa [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff] using hkNext
        · calc
            retryStageRadius run (l + 1) = run.trialRadius (k + 1) 0 := by
              simpa [retryStageRadius, retryStageOuter, retryStageInner, hNext, hkNext]
            _ = run.Δ (k + 1) := run.trialRadius_initial (k + 1) hkNextRaw
        · simpa [retryStageRadius, retryStageOuter, retryStageInner, hNext, hkNext]
      refine ⟨?_, ?_, ?_⟩
      · simpa [retryStageOuter, hStage] using hNext
      · simpa [retryStageOuter, retryStageStep, retryStageInner, hStage, hNext, hk', hj'] using
          run.iterate_update k hkRaw
      · simpa [retryStageOuter, hStage] using hRadiusNext

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage iterate update matches the
Chapter 6 accepted/rejected update rule. -/
private theorem retryStage_iterate_update
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hActive :
      run.ε < ‖retryStageGradient r run l‖) :
    run (retryStageOuter run (l + 1)) =
      if run.η1 ≤ retryStageRatio r run l then
        run (retryStageOuter run l) + retryStageStep run l
      else
        run (retryStageOuter run l) := by
  let hk : run.activeAt (retryStageOuter run l) := (retryStageActive_iff r run l).2 hActive
  have hle : retryStageInner run l ≤ run.acceptIndex (retryStageOuter run l) :=
    retryStageInner_le_acceptIndex_of_active run l hk
  by_cases hj : retryStageInner run l < run.acceptIndex (retryStageOuter run l)
  · have hRatioLt :
        retryStageRatio r run l < run.η1 := by
      have hRatioLtSub :
          TrustRegionSubproblem.reductionRatio
          ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
             gradient := retryStageGradient r run l
             hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
             hessianApprox_symm := retryStage_matrix_symm r run l
             radius := retryStageRadius run l
             radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n)
            (run (retryStageOuter run l))
            (nonlinearLeastSquaresObjective r)
            (retryStageStep run l) < run.η1 := by
        rw [retryStage_subproblem_eq r run l hk]
        simpa [TrustRegionLevenbergMarquardtAlgorithm.subproblem, retryStageStep, retryStageRadius,
          hk] using
          run.rejected_ratio_lt_eta1
            (retryStageOuter run l)
            (retryStageInner run l)
            ((retryStageActive_iff r run l).2 hActive)
            hj
      rw [retryStage_ratio_eq r run l hActive]
      exact hRatioLtSub
    rcases retryStageSucc_spec_of_rejected run l hk hj with ⟨_, hOuter, _⟩
    rw [if_neg (not_le.mpr hRatioLt)]
    exact hOuter
  · have hjEq : retryStageInner run l = run.acceptIndex (retryStageOuter run l) :=
      le_antisymm hle (Nat.le_of_not_gt hj)
    have hRatioGe :
        run.η1 ≤ retryStageRatio r run l := by
      have hRatioGeSub :
          run.η1 ≤
            TrustRegionSubproblem.reductionRatio
            ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
               gradient := retryStageGradient r run l
               hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
               hessianApprox_symm := retryStage_matrix_symm r run l
               radius := retryStageRadius run l
               radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n)
              (run (retryStageOuter run l))
              (nonlinearLeastSquaresObjective r)
              (retryStageStep run l) := by
        rw [retryStage_subproblem_eq r run l hk]
        simpa [TrustRegionLevenbergMarquardtAlgorithm.subproblem, retryStageStep, retryStageRadius,
          hk, hjEq] using
          run.accepted_ratio_ge_eta1
            (retryStageOuter run l)
            ((retryStageActive_iff r run l).2 hActive)
      rw [retryStage_ratio_eq r run l hActive]
      exact hRatioGeSub
    rcases retryStageSucc_spec_of_accepted run l hk hjEq with ⟨_, hOuter, _⟩
    rw [if_pos hRatioGe]
    exact hOuter

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage radius update satisfies the
Chapter 6 shrink/keep/expand admissible-set rule. -/
private theorem retryStage_radius_update
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (l : ℕ)
    (hActive :
      run.ε < ‖retryStageGradient r run l‖) :
    retryStageRadius run (l + 1) ∈
      trustRegionRadiusUpdateSet
        run.η1
        run.η2
        run.γ1
        run.γ2
        run.ΔBar
        (retryStageRadius run l)
        (retryStageRatio r run l)
        ‖retryStageStep run l‖ ∧
      (run.η2 ≤ retryStageRatio r run l →
        retryStageRadius run l ≤ retryStageRadius run (l + 1)) := by
  let hk : run.activeAt (retryStageOuter run l) := (retryStageActive_iff r run l).2 hActive
  have hle : retryStageInner run l ≤ run.acceptIndex (retryStageOuter run l) :=
    retryStageInner_le_acceptIndex_of_active run l hk
  by_cases hj : retryStageInner run l < run.acceptIndex (retryStageOuter run l)
  · have hRatioLt :
        retryStageRatio r run l < run.η1 := by
      have hRatioLtSub :
          TrustRegionSubproblem.reductionRatio
          ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
             gradient := retryStageGradient r run l
             hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
             hessianApprox_symm := retryStage_matrix_symm r run l
             radius := retryStageRadius run l
             radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n)
            (run (retryStageOuter run l))
            (nonlinearLeastSquaresObjective r)
            (retryStageStep run l) < run.η1 := by
        rw [retryStage_subproblem_eq r run l hk]
        simpa [TrustRegionLevenbergMarquardtAlgorithm.subproblem, retryStageStep, retryStageRadius,
          hk] using
          run.rejected_ratio_lt_eta1
            (retryStageOuter run l)
            (retryStageInner run l)
            ((retryStageActive_iff r run l).2 hActive)
            hj
      rw [retryStage_ratio_eq r run l hActive]
      exact hRatioLtSub
    rcases retryStageSucc_spec_of_rejected run l hk hj with ⟨_, _, hRadius⟩
    refine ⟨?_, fun hs => False.elim (hRatioLt.not_ge (run.eta1_le_eta2.trans hs))⟩
    rw [trustRegionRadiusUpdateSet, if_pos hRatioLt, hRadius]
    exact ⟨mul_pos run.gamma1_mem.1 (retryStage_delta_mem run l).1, le_rfl⟩
  · have hjEq : retryStageInner run l = run.acceptIndex (retryStageOuter run l) :=
      le_antisymm hle (Nat.le_of_not_gt hj)
    have hRatioGe :
        run.η1 ≤ retryStageRatio r run l := by
      have hRatioGeSub :
          run.η1 ≤
            TrustRegionSubproblem.reductionRatio
            ({ fAtCenter := nonlinearLeastSquaresObjective r (run (retryStageOuter run l))
               gradient := retryStageGradient r run l
               hessianApprox := gaussNewtonNormalMatrix r (run (retryStageOuter run l))
               hessianApprox_symm := retryStage_matrix_symm r run l
               radius := retryStageRadius run l
               radius_pos := (retryStage_delta_mem run l).1 } : TrustRegionSubproblem n)
              (run (retryStageOuter run l))
              (nonlinearLeastSquaresObjective r)
              (retryStageStep run l) := by
        rw [retryStage_subproblem_eq r run l hk]
        simpa [TrustRegionLevenbergMarquardtAlgorithm.subproblem, retryStageStep, retryStageRadius,
          hk, hjEq] using
          run.accepted_ratio_ge_eta1
            (retryStageOuter run l)
            ((retryStageActive_iff r run l).2 hActive)
      rw [retryStage_ratio_eq r run l hActive]
      exact hRatioGeSub
    rcases retryStageSucc_spec_of_accepted run l hk hjEq with ⟨_, _, hRadiusNext⟩
    have hkRaw :
        run.ε <
          trustRegionLevenbergMarquardtGradientNorm
            r
            (residualJacobianMatrix r)
            (run (retryStageOuter run l)) := by
      simpa [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff] using hk
    have hRatioEqAccepted :
        (run.subproblem
            (retryStageOuter run l)
            (run.acceptIndex (retryStageOuter run l))
            hk
            (le_rfl)).reductionRatio
          (run (retryStageOuter run l))
          (nonlinearLeastSquaresObjective r)
          (run.step
            (retryStageOuter run l)
            (run.acceptIndex (retryStageOuter run l))) =
        retryStageRatio r run l := by
      symm
      rw [retryStage_ratio_eq r run l hActive]
      rw [retryStage_subproblem_eq r run l hk]
      simp [retryStageStep, hk, hjEq]
    have hRatioEqAcceptedSource :
        (leastSquaresTrustRegionSubproblem
            (residualJacobianMatrix r (run (retryStageOuter run l)))
            (r (run (retryStageOuter run l)))
            (run.trialRadius
              (retryStageOuter run l)
              (run.acceptIndex (retryStageOuter run l)))
            (run.attempt_radius_mem
              (retryStageOuter run l)
              (run.acceptIndex (retryStageOuter run l))
              hkRaw
              le_rfl).1).reductionRatio
          (run (retryStageOuter run l))
          (nonlinearLeastSquaresObjective r)
          (run.step
            (retryStageOuter run l)
            (run.acceptIndex (retryStageOuter run l))) =
        retryStageRatio r run l := by
      simpa [TrustRegionLevenbergMarquardtAlgorithm.subproblem] using hRatioEqAccepted
    have hDeltaNext :
        run.Δ (retryStageOuter run l + 1) =
          if
            run.η2 ≤ retryStageRatio r run l ∧
              ‖retryStageStep run l‖ = retryStageRadius run l
          then
            min (run.γ2 * retryStageRadius run l) run.ΔBar
          else
            retryStageRadius run l := by
      rw [run.radius_update (retryStageOuter run l) hkRaw]
      simp [retryStageStep, retryStageRadius, hk, hjEq, hRatioEqAcceptedSource]
    have hNotShrink : ¬ retryStageRatio r run l < run.η1 := not_lt.mpr hRatioGe
    by_cases hExpand :
        run.η2 ≤ retryStageRatio r run l ∧
          ‖retryStageStep run l‖ = retryStageRadius run l
    · have hMem :
          min (run.γ2 * retryStageRadius run l) run.ΔBar ∈
            Set.Icc
              (retryStageRadius run l)
              (min (run.γ2 * retryStageRadius run l) run.ΔBar) := by
        refine ⟨?_, le_rfl⟩
        have hDeltaLe : retryStageRadius run l ≤ run.ΔBar := (retryStage_delta_mem run l).2
        have hGammaLe :
            retryStageRadius run l ≤ run.γ2 * retryStageRadius run l := by
          nlinarith [run.gamma2_gt_one, (retryStage_delta_mem run l).1]
        exact le_min hGammaLe hDeltaLe
      refine ⟨?_, fun _ => ?_⟩
      · simpa [trustRegionRadiusUpdateSet, hNotShrink, hExpand, hRadiusNext, hDeltaNext] using hMem
      · simpa [hRadiusNext, hDeltaNext, hExpand] using hMem.1
    · have hMem :
          retryStageRadius run l ∈
            Set.Icc
              (run.γ1 * retryStageRadius run l)
              (retryStageRadius run l) := by
        refine ⟨?_, le_rfl⟩
        nlinarith [run.gamma1_mem.2, (retryStage_delta_mem run l).1]
      refine ⟨?_, fun _ => ?_⟩
      · simpa [trustRegionRadiusUpdateSet, hNotShrink, hExpand, hRadiusNext, hDeltaNext] using hMem
      · simp [hRadiusNext, hDeltaNext, hExpand]

/-- Helper for Chapter07 Theorem 7.3.10: packaging the flattened retry-stage data as a Chapter 6
trust-region algorithm preserves the stagewise gradient, model, ratio, and radius data. -/
private def retryStageTrustRegionAlgorithm
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r)) :
    TrustRegionAlgorithm n (nonlinearLeastSquaresObjective r) :=
  { ε := run.ε
    η1 := run.η1
    η2 := run.η2
    γ1 := run.γ1
    γ2 := run.γ2
    β₂ := run.β₂
    x0 := run.x0
    ΔMax := run.ΔBar
    Δ0 := run.Δ0
    x := fun l ↦ run (retryStageOuter run l)
    s := retryStageStep run
    g := retryStageGradient r run
    B := fun l ↦ gaussNewtonNormalMatrix r (run (retryStageOuter run l))
    r := retryStageRatio r run
    Δ := retryStageRadius run
    epsilon_nonneg := run.epsilon_nonneg
    eta1_pos := run.eta1_pos
    eta1_le_eta2 := run.eta1_le_eta2
    eta2_lt_one := run.eta2_lt_one
    gamma1_mem := run.gamma1_mem
    gamma2_gt_one := run.gamma2_gt_one
    beta2_mem := run.beta2_mem
    deltaMax_pos := run.deltaBar_pos
    delta0_mem := run.delta0_mem
    x_zero := retryStage_x_zero r run
    delta_zero := retryStage_delta_zero run
    delta_mem := retryStage_delta_mem run
    hasGradientAt := retryStage_hasGradientAt r run hCr hC2
    B_symm := retryStage_matrix_symm r run
    step_isApproximateSolution := retryStage_step_isApproximateSolution r run
    ratio_eq := retryStage_ratio_eq r run
    iterate_update := retryStage_iterate_update r run
    radius_update := fun l h => (retryStage_radius_update r run l h).1 }

/-- Helper for Chapter07 Theorem 7.3.10: the flattened Chapter 6 stopping test is exactly the
source Levenberg-Marquardt stopping test at the sampled outer iterate. -/
private theorem retryStageTerminated_iff
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (l : ℕ) :
    (retryStageTrustRegionAlgorithm r run hCr hC2).terminatedAt l ↔
      run.terminatedAt (retryStageOuter run l) := by
  -- Both owners stop on the same gradient norm `‖J(x)ᵀ r(x)‖` at the sampled outer iterate.
  rw [TrustRegionAlgorithm.terminatedAt, TrustRegionAlgorithm.gradientNormAt_eq,
    TrustRegionLevenbergMarquardtAlgorithm.terminatedAt]
  simp [retryStageTrustRegionAlgorithm, retryStageGradient,
    trustRegionLevenbergMarquardtGradientNorm, trustRegionLevenbergMarquardtGradient,
    leastSquaresGradient]

/-- Helper for Chapter07 Theorem 7.3.10: once the flattened retry-stage run is terminated, exact
stopping of the outer LM run forces its recorded gradient to stutter. -/
private theorem retryStage_gradient_stutter
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (l : ℕ)
    (hTerm :
      (retryStageTrustRegionAlgorithm r run hCr hC2).terminatedAt l) :
    (retryStageTrustRegionAlgorithm r run hCr hC2).g (l + 1) =
      (retryStageTrustRegionAlgorithm r run hCr hC2).g l := by
  have hRunTerm : run.terminatedAt (retryStageOuter run l) :=
    (retryStageTerminated_iff r run hCr hC2 l).1 hTerm
  have hInactive : ¬ run.activeAt (retryStageOuter run l) := by
    -- Exact termination is the negation of the strict active-stage inequality.
    rw [TrustRegionLevenbergMarquardtAlgorithm.activeAt_iff,
      TrustRegionLevenbergMarquardtAlgorithm.terminatedAt_iff] at *
    exact not_lt_of_ge hRunTerm
  have hOuterSucc :
      retryStageOuter run (l + 1) = retryStageOuter run l + 1 := by
    -- Unfold one stage transition: once the sampled outer iteration is inactive, the flattened
    -- state machine immediately moves to the next outer iteration with retry index `0`.
    cases hStage : retryStageData run l with
    | mk k j =>
        have hOuterEq : retryStageOuter run l = k := by
          simp [retryStageOuter, hStage]
        have hk : ¬ run.activeAt k := by
          simpa [hOuterEq] using hInactive
        calc
          retryStageOuter run (l + 1)
              = (retryStageData run (l + 1)).1 := by
                  rfl
          _ = (k + 1, 0).1 := by
                rw [retryStageData, hStage]
                simp [hk]
          _ = retryStageOuter run l + 1 := by
                simp [retryStageOuter, hStage]
  have hIterateStutter :
      run (retryStageOuter run (l + 1)) = run (retryStageOuter run l) := by
    -- Source exact stopping keeps the outer iterate fixed after termination.
    calc
      run (retryStageOuter run (l + 1))
          = run (retryStageOuter run l + 1) := by rw [hOuterSucc]
      _ = run (retryStageOuter run l) :=
          hRun.x_eq_succ_of_terminatedAt hRunTerm
  -- Transport the iterate equality through the gradient owner `g[r]`.
  calc
    (retryStageTrustRegionAlgorithm r run hCr hC2).g (l + 1)
        = g[r](run (retryStageOuter run (l + 1))) := by
            rfl
    _ = g[r](run (retryStageOuter run l)) := by
          rw [hIterateStutter]
    _ = (retryStageTrustRegionAlgorithm r run hCr hC2).g l := by
          rfl

/-- Helper for Chapter07 Theorem 7.3.10: the flattened retry-stage run is an exact-faithful
Chapter 6 trust-region run. -/
private def retryStageExactFaithfulRun
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r)) :
    TrustRegionAlgorithm.ExactFaithfulRun n (nonlinearLeastSquaresObjective r) :=
  -- Package the flattened Chapter 6 owner directly with the exact-stop and stutter witnesses.
  { toTrustRegionAlgorithm := retryStageTrustRegionAlgorithm r run hCr hC2
    epsilon_eq_zero := hRun.epsilon_eq_zero
    gradient_stutter := retryStage_gradient_stutter r run hRun hCr hC2 }

/-- Helper for Chapter07 Theorem 7.3.10: the Chapter 6 convergence assumptions hold for the
flattened retry-stage run because all LM iterates stay in the initial sublevel set, the
Gauss-Newton normal matrices are uniformly bounded there, and the retry steps satisfy
`‖s‖ ≤ 1 * Δ`. -/
private theorem retryStageGradientConvergence
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (M2 : ℝ)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hGramBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖gaussNewtonNormalMatrix r x‖ ≤ M2) :
    TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
      (nonlinearLeastSquaresObjective r)
      (retryStageExactFaithfulRun r run hRun hCr hC2).x0
      (retryStageExactFaithfulRun r run hRun hCr hC2).subproblem
      (retryStageExactFaithfulRun r run hRun hCr hC2).s := by
  have hFlatA0 :
      TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
        (nonlinearLeastSquaresObjective r)
        (retryStageTrustRegionAlgorithm r run hCr hC2).x0
        (retryStageTrustRegionAlgorithm r run hCr hC2).subproblem
        (retryStageTrustRegionAlgorithm r run hCr hC2).s := by
    refine
      { hessianOperatorNorm_bounded := ?_
        levelSet_bounded := ?_
        contDiffOn_levelSet := ?_
        step_norm_bounded := ?_
        exists_closureTrialNeighborhood := ?_ }
    · -- Every flattened subproblem uses the Gauss-Newton normal matrix at some source iterate in
      -- the initial sublevel set, so the source uniform Gram bound applies stagewise.
      refine ⟨M2, ?_⟩
      intro l
      have hMem :
          run (retryStageOuter run l) ∈
            initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0 :=
        run_mem_initialSublevelSet r run hRun (retryStageOuter run l)
      calc
        ((retryStageTrustRegionAlgorithm r run hCr hC2).subproblem l).hessianOperatorNorm
            = ‖gaussNewtonNormalMatrix r (run (retryStageOuter run l))‖ := by
                simp [TrustRegionAlgorithm.subproblem, retryStageTrustRegionAlgorithm,
                  TrustRegionSubproblem.hessianOperatorNorm_eq]
        _ ≤ M2 := hGramBound _ hMem
    · -- The initial lower level set is exactly the source `initialSublevelSet`.
      simpa [initialSublevelSet, lowerLevelSetOn, retryStageExactFaithfulRun,
        retryStageTrustRegionAlgorithm] using hLevelSetBounded
    · -- `C²` on all of `ℝⁿ` implies the required `C¹` regularity on the level set.
      have hObjC1 : ContDiff ℝ 1 (nonlinearLeastSquaresObjective r) :=
        hC2.of_le (by norm_num)
      simpa [initialSublevelSet, lowerLevelSetOn, retryStageExactFaithfulRun,
        retryStageTrustRegionAlgorithm] using hObjC1.contDiffOn
    · -- Choose the Chapter 6 step-bound constant `η̃ = 1`; active stages are feasible, while
      -- inactive stages record the zero step.
      refine ⟨1, by norm_num, ?_⟩
      intro l
      by_cases hOuterActive : run.activeAt (retryStageOuter run l)
      · have hInner :
            retryStageInner run l ≤ run.acceptIndex (retryStageOuter run l) :=
          retryStageInner_le_acceptIndex_of_active run l hOuterActive
        have hStepLe :
            ‖retryStageStep run l‖ ≤ retryStageRadius run l := by
          simpa [retryStageStep, retryStageRadius, hOuterActive] using
            run.step_norm_le_trialRadius_of_activeAt
              (retryStageOuter run l)
              (retryStageInner run l)
              hOuterActive
              hInner
        calc
          ‖(retryStageTrustRegionAlgorithm r run hCr hC2).s l‖
              = ‖retryStageStep run l‖ := by
                  rfl
          _ ≤ retryStageRadius run l := hStepLe
          _ = 1 * ((retryStageTrustRegionAlgorithm r run hCr hC2).subproblem l).radius := by
                simp [TrustRegionAlgorithm.subproblem, retryStageTrustRegionAlgorithm]
      · have hRadiusNonneg :
            0 ≤ ((retryStageTrustRegionAlgorithm r run hCr hC2).subproblem l).radius := by
          simpa [TrustRegionAlgorithm.subproblem, retryStageTrustRegionAlgorithm] using
            le_of_lt ((retryStage_delta_mem run l).1)
        calc
          ‖(retryStageTrustRegionAlgorithm r run hCr hC2).s l‖ = 0 := by
            simp [retryStageTrustRegionAlgorithm, retryStageStep, hOuterActive]
          _ ≤ 1 * ((retryStageTrustRegionAlgorithm r run hCr hC2).subproblem l).radius := by
            nlinarith
    · -- The closure-neighborhood package can use the global neighborhood `Set.univ`.
      refine ⟨Set.univ, isOpen_univ, ?_, ?_⟩
      · intro x hx
        simp
      · have hObjC1 : ContDiff ℝ 1 (nonlinearLeastSquaresObjective r) :=
          hC2.of_le (by norm_num)
        simpa using hObjC1.contDiffOn
  -- The exact-faithful wrapper keeps the same Chapter 6 owner fields, so the assumption package
  -- transports by definition.
  simpa [retryStageExactFaithfulRun] using hFlatA0

/-- Chapter07 Theorem 7.3.10 (1): let `run` be an exact-stopping trust-region type
Levenberg-Marquardt Algorithm 7.3.9 run for `f(x) = (1 / 2) * ‖r(x)‖²` on the
canonical Jacobian field `residualJacobianMatrix r`. Assume `r` is continuously
differentiable, `f` is twice continuously differentiable, the initial sublevel set
`initialSublevelSet (nonlinearLeastSquaresObjective r) x₀` is bounded, and there exist
constants `M₁` and `M₂` such that `‖∇² f(x)‖ ≤ M₁` and
`‖gaussNewtonNormalMatrix r x‖ ≤ M₂` for every point in that initial sublevel set. Then the
canonical least-squares gradient sequence `g[r](run k)` tends to `0`. -/
theorem trustRegionLevenbergMarquardt_gaussNewtonGradient_tendsto_zero
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (M1 M2 : ℝ)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hHessianBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖hessianMatrixAt (nonlinearLeastSquaresObjective r) x‖ ≤ M1)
    (hGramBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖gaussNewtonNormalMatrix r x‖ ≤ M2) :
    Tendsto (fun k : ℕ ↦ g[r](run k)) atTop (nhds 0) := by
  let A := retryStageExactFaithfulRun r run hRun hCr hC2
  have hA0 :
      TrustRegionAlgorithm.TrustRegionAssumptionA0GradientConvergence
        (nonlinearLeastSquaresObjective r)
        A.x0
        A.subproblem
        A.s :=
    retryStageGradientConvergence r run hRun hCr hC2 M2 hLevelSetBounded hGramBound
  have hFlat :
      Tendsto A.g atTop (nhds (0 : Point)) :=
    @TrustRegionAlgorithm.tendsto_gradient_zero
      n
      (nonlinearLeastSquaresObjective r)
      A
      hA0
      { toTrustRegionAssumptionA0 := hA0.toTrustRegionAssumptionA0
        delta_nondecreasing_of_activeAt_verySuccessful := fun l hl hs =>
          (retryStage_radius_update r run l hl).2 hs }
  have hOuterRaw :
      Tendsto
        (fun k : ℕ ↦ A.g (outerStage run k))
        atTop
        (nhds (0 : Point)) :=
    hFlat.comp ((outerStage_strictMono run).tendsto_atTop)
  have hOuter :
      Tendsto
        (fun k : ℕ ↦ retryStageGradient r run (outerStage run k))
        atTop
        (nhds (0 : Point)) := by
    -- Pull the flattened gradient convergence back along the strictly increasing stage selector.
    simpa [A, retryStageExactFaithfulRun, retryStageTrustRegionAlgorithm] using hOuterRaw
  -- The selected flattened gradients are exactly the source Gauss-Newton gradients.
  exact Tendsto.congr' (Filter.Eventually.of_forall fun k ↦ outerStage_gradient_eq r run k) hOuter

/-- Chapter07 Theorem 7.3.10 (2): under the same hypotheses, including
`ContDiff ℝ 1 r` so that `residualJacobianMatrix r` is the source Jacobian field,
the objective gradients satisfy `∇ f(x_k) ⟶ 0`. -/
theorem trustRegionLevenbergMarquardt_objectiveGradient_tendsto_zero
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (hRun : run.IsExactStoppingRun)
    (hCr : ContDiff ℝ 1 r)
    (hC2 : ContDiff ℝ 2 (nonlinearLeastSquaresObjective r))
    (M1 M2 : ℝ)
    (hLevelSetBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0))
    (hHessianBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖hessianMatrixAt (nonlinearLeastSquaresObjective r) x‖ ≤ M1)
    (hGramBound :
      ∀ x ∈ initialSublevelSet (nonlinearLeastSquaresObjective r) run.x0,
        ‖gaussNewtonNormalMatrix r x‖ ≤ M2) :
    Tendsto
      (fun k : ℕ ↦ gradient (nonlinearLeastSquaresObjective r) (run k))
      atTop
      (nhds 0) := by
  have hGauss :
      Tendsto (fun k : ℕ ↦ g[r](run k)) atTop (nhds (0 : Point)) :=
    trustRegionLevenbergMarquardt_gaussNewtonGradient_tendsto_zero
      r run hRun hCr hC2 M1 M2 hLevelSetBounded hHessianBound hGramBound
  -- Rewrite the objective gradient pointwise to the Gauss-Newton gradient along the run.
  exact Tendsto.congr'
    (Filter.Eventually.of_forall fun k ↦
      (objectiveGradient_eq_gaussNewtonAlongRun r run hCr k).symm)
    hGauss

end
