/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_7
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.MetricSpace.Sequences
import SunYuanOptimizationTheoryMethods.Chapter10.StandardPenaltyProblemBridge
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_2

open Filter
open scoped BigOperators Matrix.Norms.Elementwise

noncomputable section

section

variable {n m : ℕ}

-- Domain sampling:
-- * source-facing layer: the equality-constrained KKT conclusion of Theorem 12.1.3 and the
--   accumulation-point conclusion for Algorithm 12.1.1
-- * core/canonical layer already in the repository:
--   `EqualityConstrainedProblem` from `Chapter12.EqualityConstrainedProblem` and
--   `LagrangeNewtonMethod` together with the canonical Hessian-specialized bridge predicate
--   `LagrangeNewtonMethod.IsFor` and the inverse-bound owner
--   `LagrangeNewtonMethod.HasUniformlyBoundedKKTInverse` from `Theorem_12_1_2`
-- * reused earlier proof layer: `lagrangeNewtonMethod_accumulationPoint_isRoot` and its
--   auxiliary subsequence/compactness lemmas from `Theorem_12_1_2`

namespace SunYuan1213

lemma bounded_source_inverse
    {method : LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m)}
    {problem : EqualityConstrainedProblem n m}
    {W : LagrangeNewtonPoint n → LagrangeNewtonMultiplier m → Matrix (Fin n) (Fin n) ℝ}
    (hLive : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (h : method.HasUniformlyBoundedKKTInverse problem W) :
    method.HasUniformlyBoundedSourceKKTInverse problem W := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun k hk => ?_⟩
  rw [method.sourceKktMatrixAt_eq_kktMatrixAt_of_no_termination problem W hLive]
  exact h k hk

/-- Helper for Chapter12 Theorem 12.1.3: the Jacobian action
`Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam` is exactly the multiplier-
weighted sum of equality-constraint gradients. -/
lemma constraintGradientMatrix_mul_eq_constraintGradientCombination
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Compare both vectors coordinatewise after unfolding the matrix action and the gradient sum.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Helper for Chapter12 Theorem 12.1.3: under the global `C¹` regularity inherited from the
source `C²` hypotheses, the equality-constrained Lagrangian gradient is
`∇ f(x) - A(x) λ`. -/
lemma gradient_lagrangian_eq_objective_sub_constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (x : LagrangeNewtonPoint n)
    (lam : LagrangeNewtonMultiplier m)
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    gradient (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  -- Transport the Chapter 8 Euclidean Lagrangian gradient formula across the equality-only bridge.
  have hToLp : ContDiffAt ℝ 2 (WithLp.toLp 2 : (Fin n → ℝ) → LagrangeNewtonPoint n) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 2 problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.objective
          x.ofLp ∧
        ∀ i,
          ContDiffAt ℝ 2
            (problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.constraint i)
            x.ofLp := by
    constructor
    · -- The bridge objective is the source objective precomposed with the linear `toLp` map.
      change ContDiffAt ℝ 2 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC2.contDiffAt.comp x.ofLp hToLp
    · intro i
      -- Each transported Chapter 8 constraint is the original equality constraint precomposed
      -- with the same linear `toLp` map.
      change ContDiffAt ℝ 2 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC2 i).contDiffAt.comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ
        problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.HasConstraintGradientsAt
        x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem
      x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.euclideanObjective =
        problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m,
        problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.euclideanConstraint i =
          problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem.euclideanLagrangian
          lam.ofLp =
        fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Euclidean Chapter 8 Lagrangian directly through the equality-only bridge.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the Euclidean constrained-problem identity into the native Chapter 12 owners.
  simpa [EqualityConstrainedProblem.toStandardPenaltyProblem,
    EqualityConstrainedProblem.lagrangian_eq,
    EqualityConstrainedProblem.constraintGradientCombination_eq,
    constraintGradientMatrix_mul_eq_constraintGradientCombination]
    using hGradientEq

/-- Helper for Chapter12 Theorem 12.1.3: a root of the Chapter 12 Lagrange-Newton residual is
already a KKT point of the fixed equality-constrained problem. -/
lemma lagrangeNewtonRoot_isKKTPoint
    (problem : EqualityConstrainedProblem n m)
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hRoot : IsLagrangeNewtonRoot problem xStar lamStar) :
    problem.IsKKTPoint xStar lamStar := by
  rw [EqualityConstrainedProblem.isKKTPoint_iff]
  rw [isLagrangeNewtonRoot_iff, lagrangeNewtonRootResidual_eq] at hRoot
  -- Split the vanishing residual into feasibility and stationarity components.
  have hStationarityResidual :
      gradient problem.objective xStar -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lamStar = 0 := by
    simpa using congrArg Prod.fst hRoot
  have hConstraintVector :
      problem.constraintVector xStar = 0 := by
    simpa using congrArg Prod.snd hRoot
  constructor
  · -- Feasibility is exactly vanishing of the equality-constraint vector.
    change xStar ∈ problem.feasibleSet
    refine (problem.mem_feasibleSet_iff xStar).2 ?_
    intro i
    have hi : problem.constraintVector xStar i = 0 := by
      exact congrArg (fun v : LagrangeNewtonMultiplier m ↦ v i) hConstraintVector
    simpa using hi
  · -- Replace the Lagrangian gradient by the root residual's stationarity block.
    rw [gradient_lagrangian_eq_objective_sub_constraintGradientMatrix]
    · exact hStationarityResidual
    · exact hObjectiveC2
    · exact hConstraintC2

/-- Helper for Chapter12 Theorem 12.1.3: if the selected multiplier tail is frequently bounded,
then a strict-mono refinement of the selected primal-dual iterates converges to some
`(xStar, lamStar)`. This is the compactness bridge needed to feed Theorem 12.1.2 from a primal
accumulation subsequence. -/
lemma selectedPrimalDualClusterOfFrequentlyBoundedMultiplier
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    {xStar : LagrangeNewtonPoint n} {φ : ℕ → ℕ}
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hFrequentlyBounded :
      ∃ R : ℝ, ∃ᶠ k in atTop, ‖method.multiplier (φ k + 1)‖ ≤ R) :
    ∃ lamStar : LagrangeNewtonMultiplier m, ∃ χ : ℕ → ℕ,
      StrictMono χ ∧
        Tendsto
          (fun k : ℕ ↦ method.primalDualIterate (φ (χ k) + 1))
          atTop
          (nhds (xStar, lamStar)) := by
  rcases hFrequentlyBounded with ⟨R, hFrequentlyBounded⟩
  have hFrequentlyInClosedBall :
      ∃ᶠ k in atTop,
        method.multiplier (φ k + 1) ∈
          Metric.closedBall (0 : LagrangeNewtonMultiplier m) (max R 0) := by
    refine hFrequentlyBounded.mono ?_
    intro k hk
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact le_trans hk (le_max_left _ _)
  rcases tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_closedBall
        (x := (0 : LagrangeNewtonMultiplier m))
        (r := max R 0))
      hFrequentlyInClosedBall with
    ⟨lamStar, _hClosure, χ, hχ, hχTendsto⟩
  have hxRefined :
      Tendsto
        (fun k : ℕ ↦ method.iterate (φ (χ k) + 1))
        atTop
        (nhds xStar) := by
    convert hxStar.comp hχ.tendsto_atTop using 1
    funext k
    rfl
  refine ⟨lamStar, χ, hχ, ?_⟩
  -- Pair the refined primal limit with the extracted multiplier limit.
  simpa [LagrangeNewtonMethod.primalDualIterate] using hxRefined.prodMk_nhds hχTendsto

/-- Helper for Chapter12 Theorem 12.1.3: if the selected multiplier subsequence were frequently
bounded while `xStar` were not a KKT point, the bounded tail would yield a primal-dual
accumulation point, Theorem 12.1.2 would turn that pair into a root, and the root/KKT bridge
above would contradict `hNoKKT`. -/
lemma selectedMultiplier_not_frequently_bounded
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    {xStar : LagrangeNewtonPoint n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hGeneratedAlongSubsequence :
      ∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hNoKKT : ¬ ∃ lamStar : LagrangeNewtonMultiplier m, problem.IsKKTPoint xStar lamStar) :
    ¬ ∃ R : ℝ, ∃ᶠ k in atTop, ‖method.multiplier (φ k + 1)‖ ≤ R := by
  intro hFrequentlyBounded
  rcases
      selectedPrimalDualClusterOfFrequentlyBoundedMultiplier method hxStar hFrequentlyBounded
    with
    ⟨lamStar, χ, hχ, hAccumulation⟩
  let ψ : ℕ → ℕ := φ ∘ χ
  have hψ : StrictMono ψ := hφ.comp hχ
  have hLive : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j :=
    fun j hj => hGeneratedAlongSubsequence j j hj (hφ.id_le j)
  have hRoot :
      IsLagrangeNewtonRoot problem xStar lamStar := by
    -- Reuse Theorem 12.1.2 after normalizing the Hessian surface back to its canonical owner.
    refine
      lagrangeNewtonMethod_accumulationPoint_isRoot
        problem
        method
        (xStar := xStar)
        (lamStar := lamStar)
        (φ := ψ)
        ?_
        hObjectiveC2
        hConstraintC2
        ?_
        hψ

        ?_
    · simpa [ψ, Function.comp, hessianMatrixAt] using hMethod
    · exact bounded_source_inverse hLive hBoundedInverse
    · -- The extracted accumulation pair is already along the refined subsequence `ψ`.
      simpa only [ψ, Function.comp_apply, method.sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination hLive] using hAccumulation
  have hKKT : problem.IsKKTPoint xStar lamStar :=
    lagrangeNewtonRoot_isKKTPoint problem hObjectiveC2 hConstraintC2 hRoot
  exact hNoKKT ⟨lamStar, hKKT⟩

/-- Helper for Chapter12 Theorem 12.1.3: on the selected subsequence, failure of frequent
boundedness is equivalent to divergence of the multiplier norms to `+∞`. This is the exact
source-facing reformulation used in the final contradiction branch. -/
lemma selectedMultiplierNorm_tendsto_atTop
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    {φ : ℕ → ℕ}
    (hNotFrequentlyBounded :
      ¬ ∃ R : ℝ, ∃ᶠ k in atTop, ‖method.multiplier (φ k + 1)‖ ≤ R) :
    Tendsto (fun k : ℕ ↦ ‖method.multiplier (φ k + 1)‖) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro R
  by_cases hR : R ≤ 0
  · refine ⟨0, ?_⟩
    intro k hk
    exact le_trans hR (norm_nonneg _)
  · have hNotFreqLe :
      ¬ ∃ᶠ k in atTop, ‖method.multiplier (φ k + 1)‖ ≤ R := by
      intro hFreq
      exact hNotFrequentlyBounded ⟨R, hFreq⟩
    rw [Filter.frequently_atTop] at hNotFreqLe
    push Not at hNotFreqLe
    rcases hNotFreqLe with ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    exact le_of_lt (hN k hk)

/-- Helper for Chapter12 Theorem 12.1.3: the full stage-merit sequence is antitone on the active
tail, so every selected stage inherits a uniform merit bound from stage `1`. -/
lemma meritSequence_antitone
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    :
    Antitone
      (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))) := by
  let stageMerit :=
    fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))
  have hMeritFunctionEq :
      method.meritFunction = lagrangeNewtonMeritFunction problem :=
    hMethod.meritFunction_eq
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hNotTerminated : ¬ method.terminatedAt (k + 1) :=
    hAllStagesNotTerminated (k + 1) (Nat.succ_le_succ (Nat.zero_le _))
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
    -- Rewrite the owner merit into the squared residual norm.
    dsimp [stageMerit]
    rw [hMeritFunctionEq, lagrangeNewtonMeritFunction_eq]
    positivity
  have hStepNonneg : 0 ≤ method.stepSizeAt (k + 1) := by
    rw [LagrangeNewtonMethod.stepSizeAt_eq, lagrangeNewtonStepSize_eq]
    positivity
  have hDecrease :
      stageMerit (k + 1) ≤
        (1 - method.beta * method.stepSizeAt (k + 1)) * stageMerit k := by
    -- Rewrite the accepted trial pair as the next stage iterate and multiplier.
    dsimp [stageMerit]
    rw [lagrangeNewtonSufficientDecrease_iff] at hSufficientDecrease
    simpa [hPointUpdate, hMultiplierUpdate, Nat.add_assoc] using hSufficientDecrease
  have hFactorBound :
      (1 - method.beta * method.stepSizeAt (k + 1)) * stageMerit k ≤ stageMerit k := by
    have hBetaStepNonneg : 0 ≤ method.beta * method.stepSizeAt (k + 1) :=
      mul_nonneg method.beta_mem.1.le hStepNonneg
    nlinarith
  exact hDecrease.trans hFactorBound

/-- Helper for Chapter12 Theorem 12.1.3: the selected Step-2 system can be rewritten with the
shifted dual unknown `λ_k + δλ_k`, so the right-hand side depends only on the primal iterate
`x_k`. This is the Lean form of the source equation `(12.1.24)`. -/
lemma selectedShiftedDirectionEquation_asKktSolve
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {φ : ℕ → ℕ}
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (k : ℕ) :
    (method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        (φ k + 1)).mulVec
      (Sum.elim
        (method.pointDirection (φ k + 1))
        (method.multiplier (φ k + 1) + method.multiplierDirection (φ k + 1))) =
        Sum.elim
          (-(lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              0).1)
          (lagrangeNewtonRootResidual problem
              (method.iterate (φ k + 1))
              0).2 := by
  let x := method.iterate (φ k + 1)
  let lam := method.multiplier (φ k + 1)
  let δx := method.pointDirection (φ k + 1)
  let δlam := method.multiplierDirection (φ k + 1)
  let W := hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x
  let A := problem.constraintGradientMatrix x
  have hBase :
      (method.kktMatrixAt problem
          (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
          (φ k + 1)).mulVec
        (Sum.elim δx δlam) =
          Sum.elim
            (-(lagrangeNewtonRootResidual problem x lam).1)
            (lagrangeNewtonRootResidual problem x lam).2 := by
    -- Start from the already proved selected-stage KKT solve for `(δx_k, δλ_k)`.
    simpa [x, lam, δx, δlam] using
      selectedDirectionEquation_asKktSolve problem method hMethod hAllStagesNotTerminated k
  have hBaseSystem :
      SatisfiesEqualityConstrainedQpKKTSystem
        W
        A
        (-(lagrangeNewtonRootResidual problem x lam).1)
        (lagrangeNewtonRootResidual problem x lam).2
        δx
        δlam := by
    -- Read the block-matrix equation as separate primal and dual identities.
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
              simp [lagrangeNewtonRootResidual_eq, Matrix.toEuclideanLin_apply, sub_eq_add_neg]
              ring
  have hShiftedDual :
      -A.transpose.mulVec δx = (lagrangeNewtonRootResidual problem x 0).2 := by
    -- The feasibility residual does not involve the multiplier.
    simpa [lagrangeNewtonRootResidual_eq, x, A] using hBaseSystem.dual_eq
  -- Repackage the shifted primal/dual equations into the block KKT solve.
  simpa [x, lam, δx, δlam, W, A, LagrangeNewtonMethod.kktMatrixAt_eq,
    EqualityConstrainedProblem.lagrangeNewtonKKTMatrix_eq, kktMatrix_eq] using
    (kktMatrix_mulVec_sumElim_iff
      W
      A
      (-(lagrangeNewtonRootResidual problem x 0).1)
      (lagrangeNewtonRootResidual problem x 0).2
      δx
      (lam + δlam)).2 ⟨hShiftedPrimal, hShiftedDual⟩

/-- Helper for Chapter12 Theorem 12.1.3: the selected multiplier directions `δλ_k` are uniformly
bounded once the merit sequence is controlled by stage `1` and the inverse KKT bound is
available. -/
lemma selectedMultiplierDirection_bounded
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hBoundedInverse :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {φ : ℕ → ℕ}
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∃ D : ℝ, ∀ k : ℕ, ‖method.multiplierDirection (φ k + 1)‖ ≤ D := by
  rw [LagrangeNewtonMethod.hasUniformlyBoundedKKTInverse_iff] at hBoundedInverse
  rcases hBoundedInverse with ⟨inverseBound, hInverseBoundNonneg, hInverseBound⟩
  let selectedMerit : ℕ → ℝ :=
    fun k : ℕ ↦
      lagrangeNewtonMeritFunction problem
        (method.iterate (φ k + 1))
        (method.multiplier (φ k + 1))
  let selectedResidual : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k : ℕ ↦
      lagrangeNewtonRootResidual problem
        (method.iterate (φ k + 1))
        (method.multiplier (φ k + 1))
  let selectedResidualStack : ℕ → Fin n ⊕ Fin m → ℝ :=
    fun k : ℕ ↦ Sum.elim (-(selectedResidual k).1.ofLp) (selectedResidual k).2.ofLp
  let selectedDirectionStack : ℕ → Fin n ⊕ Fin m → ℝ :=
    fun k : ℕ ↦
      Sum.elim
        (method.pointDirection (φ k + 1)).ofLp
        (method.multiplierDirection (φ k + 1)).ofLp
  let meritBound : ℝ :=
    lagrangeNewtonMeritFunction problem (method.iterate 1) (method.multiplier 1)
  let residualScalarBound : ℝ := meritBound + 1
  let directionCoordBound : ℝ := (n + m : ℝ) * inverseBound * residualScalarBound
  have hMeritAntitone :
      Antitone
        (fun k : ℕ ↦ method.meritFunction (method.iterate (k + 1)) (method.multiplier (k + 1))) :=
    meritSequence_antitone problem method hMethod hAllStagesNotTerminated
  have hMeritBoundNonneg : 0 ≤ meritBound := by
    -- The stage-1 merit is a squared residual norm.
    dsimp [meritBound]
    rw [lagrangeNewtonMeritFunction_eq]
    positivity
  have hResidualScalarBoundNonneg : 0 ≤ residualScalarBound := by
    dsimp [residualScalarBound]
    linarith
  have hDirectionCoordBoundNonneg : 0 ≤ directionCoordBound := by
    dsimp [directionCoordBound]
    positivity
  have hSelectedMeritLe : ∀ k : ℕ, selectedMerit k ≤ meritBound := by
    intro k
    -- Compare each selected stage with stage `1` through the antitone full-tail merit sequence.
    have hLe := hMeritAntitone (Nat.zero_le (φ k))
    simpa [selectedMerit, meritBound, hMethod.meritFunction_eq] using hLe
  have hResidualNormBound :
      ∀ k : ℕ, ‖WithLp.toLp 2 (selectedResidual k)‖ ≤ residualScalarBound := by
    intro k
    have hNormSqLe : ‖WithLp.toLp 2 (selectedResidual k)‖ ^ (2 : ℕ) ≤ meritBound := by
      simpa [selectedMerit, selectedResidual, lagrangeNewtonMeritFunction_eq] using! hSelectedMeritLe k
    dsimp [residualScalarBound]
    nlinarith [hNormSqLe, norm_nonneg (WithLp.toLp 2 (selectedResidual k)), hMeritBoundNonneg]
  have hResidualCoordBound :
      ∀ k : ℕ, ∀ i : Fin n ⊕ Fin m, ‖selectedResidualStack k i‖ ≤ residualScalarBound := by
    intro k i
    cases i with
    | inl i =>
        have hCoord :
            ‖(selectedResidual k).1 i‖ ≤ ‖(selectedResidual k).1‖ := by
          simpa using (PiLp.norm_apply_le (x := (selectedResidual k).1) i)
        have hPair :
            ‖(selectedResidual k).1‖ ≤ ‖WithLp.toLp 2 (selectedResidual k)‖ :=
          WithLp.norm_fst_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (selectedResidual k))
        simpa [selectedResidualStack] using hCoord.trans (hPair.trans (hResidualNormBound k))
    | inr i =>
        have hCoord :
            ‖(selectedResidual k).2 i‖ ≤ ‖(selectedResidual k).2‖ := by
          simpa using (PiLp.norm_apply_le (x := (selectedResidual k).2) i)
        have hPair :
            ‖(selectedResidual k).2‖ ≤ ‖WithLp.toLp 2 (selectedResidual k)‖ :=
          WithLp.norm_snd_le (LagrangeNewtonPoint n) (WithLp.toLp 2 (selectedResidual k))
        simpa [selectedResidualStack] using hCoord.trans (hPair.trans (hResidualNormBound k))
  have hDirectionCoordBound :
      ∀ k : ℕ, ∀ i : Fin n ⊕ Fin m, ‖selectedDirectionStack k i‖ ≤ directionCoordBound := by
    intro k
    let A :=
      method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        (φ k + 1)
    have hOne : 1 ≤ φ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
    rcases hInverseBound (φ k + 1) hOne with ⟨hAUnit, hAInvNorm⟩
    have hADetUnit : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det A).1 hAUnit
    have hSolve :
        A.mulVec (selectedDirectionStack k) = selectedResidualStack k := by
      -- Use the selected stage KKT solve and put both sides into the stacked coordinate form.
      simpa [A, selectedDirectionStack, selectedResidualStack] using
        selectedDirectionEquation_asKktSolve problem method hMethod hAllStagesNotTerminated k
    have hDirectionStackEq :
        selectedDirectionStack k = A⁻¹.mulVec (selectedResidualStack k) := by
      -- Solve the linear system explicitly through the inverse KKT matrix.
      apply (Matrix.mulVec_injective_of_isUnit hAUnit)
      calc
        A.mulVec (selectedDirectionStack k) = selectedResidualStack k := hSolve
        _ = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).mulVec (selectedResidualStack k) := by
          symm
          exact Matrix.one_mulVec (selectedResidualStack k)
        _ = (A * A⁻¹).mulVec (selectedResidualStack k) := by
          rw [Matrix.mul_nonsing_inv A hADetUnit]
        _ = A.mulVec (A⁻¹.mulVec (selectedResidualStack k)) := by
          symm
          rw [Matrix.mulVec_mulVec]
    intro i
    calc
      ‖selectedDirectionStack k i‖ = ‖(A⁻¹).mulVec (selectedResidualStack k) i‖ := by
        rw [hDirectionStackEq]
      _ ≤ (n + m : ℝ) * ‖A⁻¹‖ * residualScalarBound := by
        simpa [Fintype.card_sum, mul_assoc] using
          matrixMulVec_coord_bound_of_entrywiseNorm
            (A := A⁻¹)
            hResidualScalarBoundNonneg
            (hResidualCoordBound k)
            i
      _ ≤ (n + m : ℝ) * inverseBound * residualScalarBound := by
        gcongr
      _ = directionCoordBound := rfl
  refine ⟨(m : ℝ) * directionCoordBound, ?_⟩
  intro k
  -- Convert the coordinatewise dual bound into the Euclidean norm bound for `δλ_k`.
  refine
    euclideanNorm_le_card_mul_of_coord_le
      hDirectionCoordBoundNonneg ?_ |>.trans ?_
  · intro i
    have hCoord :
        ‖(method.multiplierDirection (φ k + 1)).ofLp i‖ ≤ directionCoordBound := by
      simpa [selectedDirectionStack] using hDirectionCoordBound k (Sum.inr i)
    simpa using hCoord
  · simp

/-- Helper for Chapter12 Theorem 12.1.3: along a primal accumulation subsequence, the shifted
dual quantity `λ_k + δλ_k` is uniformly bounded because its KKT right-hand side is the residual
`(-∇f(x_k), c(x_k))` at multiplier `0`, which stays bounded near `xStar`. -/
lemma selectedShiftedMultiplier_bounded_of_primalAccumulation
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {xStar : LagrangeNewtonPoint n}
    {φ : ℕ → ℕ}
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    ∃ B : ℝ, ∀ k : ℕ,
      ‖method.multiplier (φ k + 1) + method.multiplierDirection (φ k + 1)‖ ≤ B := by
  rw [LagrangeNewtonMethod.hasUniformlyBoundedKKTInverse_iff] at hBoundedInverse
  rcases hBoundedInverse with ⟨inverseBound, hInverseBoundNonneg, hInverseBound⟩
  let selectedResidual : ℕ → LagrangeNewtonPoint n × LagrangeNewtonMultiplier m :=
    fun k : ℕ ↦ lagrangeNewtonRootResidual problem (method.iterate (φ k + 1)) 0
  let selectedResidualStack : ℕ → Fin n ⊕ Fin m → ℝ :=
    fun k : ℕ ↦ Sum.elim (-(selectedResidual k).1.ofLp) (selectedResidual k).2.ofLp
  let selectedShiftedDirectionStack : ℕ → Fin n ⊕ Fin m → ℝ :=
    fun k : ℕ ↦
      Sum.elim
        (method.pointDirection (φ k + 1)).ofLp
        (method.multiplier (φ k + 1) + method.multiplierDirection (φ k + 1)).ofLp
  have hSelectedResidual :
      Tendsto selectedResidual atTop (nhds (lagrangeNewtonRootResidual problem xStar 0)) := by
    have hResidualContinuous :
        Continuous
          (fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            lagrangeNewtonRootResidual problem p.1 p.2) :=
      lagrangeNewtonRootResidual_continuous problem hObjectiveC2 hConstraintC2
    have hPairTendsto :
        Tendsto
          (fun k : ℕ ↦
            (method.iterate (φ k + 1), (0 : LagrangeNewtonMultiplier m)))
          atTop
          (nhds (xStar, (0 : LagrangeNewtonMultiplier m))) := by
      exact hxStar.prodMk_nhds tendsto_const_nhds
    -- Repackage the primal limit as a primal-dual limit with fixed multiplier `0`.
    change
      Tendsto
        ((fun p : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m ↦
            lagrangeNewtonRootResidual problem p.1 p.2) ∘
          fun k : ℕ ↦ (method.iterate (φ k + 1), (0 : LagrangeNewtonMultiplier m)))
        atTop
        (nhds (lagrangeNewtonRootResidual problem xStar 0))
    simpa [selectedResidual, Function.comp] using
      hResidualContinuous.continuousAt.tendsto.comp hPairTendsto
  have hSelectedResidualBounded :
      Bornology.IsBounded (Set.range selectedResidual) :=
    Metric.isBounded_range_of_tendsto selectedResidual hSelectedResidual
  rcases
      (Metric.isBounded_iff_subset_closedBall
        (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m)).1
        hSelectedResidualBounded with
    ⟨residualBound, hResidualBoundRange⟩
  let directionCoordBound : ℝ := (n + m : ℝ) * inverseBound * residualBound
  have hResidualBoundNonneg : 0 ≤ residualBound := by
    have hMem : selectedResidual 0 ∈
        Metric.closedBall (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) residualBound :=
      hResidualBoundRange ⟨0, rfl⟩
    have hDist :
        dist (selectedResidual 0) (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ≤
          residualBound := by
      simpa [Metric.mem_closedBall] using hMem
    have hNormLe : ‖selectedResidual 0‖ ≤ residualBound := by
      simpa [dist_eq_norm] using hDist
    exact le_trans (norm_nonneg (selectedResidual 0)) hNormLe
  have hDirectionCoordBoundNonneg : 0 ≤ directionCoordBound := by
    dsimp [directionCoordBound]
    positivity
  have hResidualNormBound :
      ∀ k : ℕ, ‖selectedResidual k‖ ≤ residualBound := by
    intro k
    have hMem : selectedResidual k ∈
        Metric.closedBall (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) residualBound :=
      hResidualBoundRange ⟨k, rfl⟩
    have hDist :
        dist (selectedResidual k) (0 : LagrangeNewtonPoint n × LagrangeNewtonMultiplier m) ≤
          residualBound := by
      simpa [Metric.mem_closedBall] using hMem
    simpa [dist_eq_norm] using hDist
  have hResidualCoordBound :
      ∀ k : ℕ, ∀ i : Fin n ⊕ Fin m, ‖selectedResidualStack k i‖ ≤ residualBound := by
    intro k i
    cases i with
    | inl i =>
        have hCoord :
            ‖(selectedResidual k).1 i‖ ≤ ‖(selectedResidual k).1‖ := by
          simpa using (PiLp.norm_apply_le (x := (selectedResidual k).1) i)
        have hPair :
            ‖(selectedResidual k).1‖ ≤ ‖selectedResidual k‖ :=
          norm_fst_le (selectedResidual k)
        simpa [selectedResidualStack] using hCoord.trans (hPair.trans (hResidualNormBound k))
    | inr i =>
        have hCoord :
            ‖(selectedResidual k).2 i‖ ≤ ‖(selectedResidual k).2‖ := by
          simpa using (PiLp.norm_apply_le (x := (selectedResidual k).2) i)
        have hPair :
            ‖(selectedResidual k).2‖ ≤ ‖selectedResidual k‖ :=
          norm_snd_le (selectedResidual k)
        simpa [selectedResidualStack] using hCoord.trans (hPair.trans (hResidualNormBound k))
  have hShiftedDirectionCoordBound :
      ∀ k : ℕ, ∀ i : Fin n ⊕ Fin m, ‖selectedShiftedDirectionStack k i‖ ≤ directionCoordBound := by
    intro k
    let A :=
      method.kktMatrixAt problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x)
        (φ k + 1)
    have hOne : 1 ≤ φ k + 1 := Nat.succ_le_succ (Nat.zero_le _)
    rcases hInverseBound (φ k + 1) hOne with ⟨hAUnit, hAInvNorm⟩
    have hADetUnit : IsUnit A.det :=
      (Matrix.isUnit_iff_isUnit_det A).1 hAUnit
    have hSolve :
        A.mulVec (selectedShiftedDirectionStack k) = selectedResidualStack k := by
      -- Use the shifted KKT solve whose right-hand side depends only on `x_k`.
      simpa [A, selectedShiftedDirectionStack, selectedResidualStack] using
        selectedShiftedDirectionEquation_asKktSolve
          problem method hMethod hAllStagesNotTerminated k
    have hShiftedDirectionStackEq :
        selectedShiftedDirectionStack k = A⁻¹.mulVec (selectedResidualStack k) := by
      -- Solve the shifted linear system through the inverse KKT matrix.
      apply (Matrix.mulVec_injective_of_isUnit hAUnit)
      calc
        A.mulVec (selectedShiftedDirectionStack k) = selectedResidualStack k := hSolve
        _ = (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ).mulVec (selectedResidualStack k) := by
          symm
          exact Matrix.one_mulVec (selectedResidualStack k)
        _ = (A * A⁻¹).mulVec (selectedResidualStack k) := by
          rw [Matrix.mul_nonsing_inv A hADetUnit]
        _ = A.mulVec (A⁻¹.mulVec (selectedResidualStack k)) := by
          symm
          rw [Matrix.mulVec_mulVec]
    intro i
    calc
      ‖selectedShiftedDirectionStack k i‖ =
          ‖(A⁻¹).mulVec (selectedResidualStack k) i‖ := by
            rw [hShiftedDirectionStackEq]
      _ ≤ (n + m : ℝ) * ‖A⁻¹‖ * residualBound := by
        simpa [Fintype.card_sum, mul_assoc] using
          matrixMulVec_coord_bound_of_entrywiseNorm
            (A := A⁻¹)
            hResidualBoundNonneg
            (hResidualCoordBound k)
            i
      _ ≤ (n + m : ℝ) * inverseBound * residualBound := by
        gcongr
      _ = directionCoordBound := rfl
  refine ⟨(m : ℝ) * directionCoordBound, ?_⟩
  intro k
  -- Convert the coordinatewise shifted-dual bound into the Euclidean norm bound for `λ_k+δλ_k`.
  refine
    euclideanNorm_le_card_mul_of_coord_le
      hDirectionCoordBoundNonneg ?_ |>.trans ?_
  · intro i
    have hCoord :
        ‖(method.multiplier (φ k + 1) + method.multiplierDirection (φ k + 1)).ofLp i‖ ≤
          directionCoordBound := by
      simpa [selectedShiftedDirectionStack] using hShiftedDirectionCoordBound k (Sum.inr i)
    simpa using hCoord
  · simp

/-- Helper for Chapter12 Theorem 12.1.3: once the full primal tail converges to `xStar`, a
frequently bounded multiplier tail would produce a primal-dual accumulation point and therefore a
KKT multiplier at `xStar`, contradicting `hNoKKT`. -/
lemma multiplier_not_frequently_bounded_of_iterateTailTendsto
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    (hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {xStar : LagrangeNewtonPoint n}
    (hxTail : Tendsto (fun k : ℕ ↦ method.iterate (k + 1)) atTop (nhds xStar))
    (hNoKKT : ¬ ∃ lamStar : LagrangeNewtonMultiplier m, problem.IsKKTPoint xStar lamStar) :
    ¬ ∃ R : ℝ, ∃ᶠ k in atTop, ‖method.multiplier (k + 1)‖ ≤ R := by
  intro hFrequentlyBounded
  rcases
      selectedPrimalDualClusterOfFrequentlyBoundedMultiplier
        (method := method)
        (xStar := xStar)
        (φ := id)
        (by simpa using hxTail)
        hFrequentlyBounded with
    ⟨lamStar, χ, hχ, hAccumulation⟩
  have hGeneratedAlongχ :
      ∀ k j : ℕ, 1 ≤ j → j ≤ χ k → ¬ method.terminatedAt j := by
    intro k j hj _hjle
    exact hAllStagesNotTerminated j hj
  have hRoot :
      IsLagrangeNewtonRoot problem xStar lamStar := by
    -- Reuse Theorem 12.1.2 on the full tail after extracting the bounded multiplier refinement.
    refine
      lagrangeNewtonMethod_accumulationPoint_isRoot
        problem
        method
        (xStar := xStar)
        (lamStar := lamStar)
        (φ := χ)
        ?_
        hObjectiveC2
        hConstraintC2
        ?_
        hχ

        ?_
    · simpa [hessianMatrixAt] using hMethod
    · exact bounded_source_inverse hAllStagesNotTerminated hBoundedInverse
    · simpa only [id_eq, method.sourcePrimalDualIterate_eq_primalDualIterate_of_no_termination hAllStagesNotTerminated] using hAccumulation
  have hKKT : problem.IsKKTPoint xStar lamStar :=
    lagrangeNewtonRoot_isKKTPoint problem hObjectiveC2 hConstraintC2 hRoot
  exact hNoKKT ⟨lamStar, hKKT⟩

end SunYuan1213

open SunYuan1213 in
/-- Chapter12 Theorem 12.1.3: assume `problem.objective` and every component of
`problem.constraint` are twice continuously differentiable. If the stagewise KKT matrices
`(12.1.12)` along the Algorithm 12.1.1 sequence generated by the canonical owner `method`,
with the Hessian field specialized to the Lagrangian Hessian from Theorem 12.1.2 and whose
Step-2 equation and merit-function root condition are related to `problem` by that canonical
owner bridge, have uniformly bounded inverse norm, then every accumulation point of the
primal iterate sequence `{x_k}` is a KKT point of the
equality-constrained problem `(12.1.1)`-`(12.1.2)`. The accumulation-point hypothesis is
encoded by a strictly
monotone subsequence of the source stages `k ≥ 1` converging to `xStar`, and
`hGeneratedAlongSubsequence` records that every stage up to each selected index is still
nonterminated, so the subsequence comes from the genuine Algorithm 12.1.1 update chain rather
than an arbitrary post-termination tail of the totalized owner. -/
theorem lagrangeNewton_accumulationPoint_isKKTPoint
    (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦
          (Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ]
                LagrangeNewtonPoint n →L[ℝ] LagrangeNewtonPoint n).symm
            (hessianAt
              (fun y : LagrangeNewtonPoint n ↦ problem.lagrangian y lam)
              x)))
    {xStar : LagrangeNewtonPoint n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hGeneratedAlongSubsequence :
      ∀ k j : ℕ, 1 ≤ j → j ≤ φ k → ¬ method.terminatedAt j)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    ∃ lamStar : LagrangeNewtonMultiplier m, problem.IsKKTPoint xStar lamStar := by
  -- Route correction: instead of rebuilding the source tail-summability package `(12.1.21)`-
  -- `(12.1.33)`, bound `δλ_k` and `λ_k + δλ_k` directly on the original selected subsequence and
  -- contradict the existing "not frequently bounded" multiplier lemma.
  by_contra hNoKKT
  have hMethod' :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x) := by
    -- Normalize the Hessian surface once before using the Theorem 12.1.2 helpers.
    simpa [hessianMatrixAt] using hMethod
  have hBoundedInverse' :
      method.HasUniformlyBoundedKKTInverse problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x) := by
    -- Use the same canonical Hessian surface for the inverse-bound API.
    simpa [hessianMatrixAt] using hBoundedInverse
  have hAllStagesNotTerminated :
      ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j :=
    allStagesNotTerminated method hφ hGeneratedAlongSubsequence
  have hMultiplierNotFrequentlyBounded :
      ¬ ∃ R : ℝ, ∃ᶠ k in atTop, ‖method.multiplier (φ k + 1)‖ ≤ R :=
    selectedMultiplier_not_frequently_bounded
      problem
      method
      hMethod
      hObjectiveC2
      hConstraintC2
      hBoundedInverse
      hφ
      hGeneratedAlongSubsequence
      hxStar
      hNoKKT
  rcases
      selectedMultiplierDirection_bounded
        problem method hMethod' hBoundedInverse' hAllStagesNotTerminated with
    ⟨directionBound, hDirectionBound⟩
  rcases
      selectedShiftedMultiplier_bounded_of_primalAccumulation
        problem method hMethod' hObjectiveC2 hConstraintC2 hBoundedInverse'
        hAllStagesNotTerminated hxStar with
    ⟨shiftedBound, hShiftedBound⟩
  have hFrequentlyBounded :
      ∃ R : ℝ, ∃ᶠ k in atTop, ‖method.multiplier (φ k + 1)‖ ≤ R := by
    refine ⟨shiftedBound + directionBound, (Filter.Eventually.of_forall ?_).frequently⟩
    intro k
    -- Recover `λ_k` from the bounded shifted quantity `(λ_k + δλ_k)` and the bounded direction
    -- `δλ_k` by the triangle inequality.
    calc
      ‖method.multiplier (φ k + 1)‖
          ≤ ‖method.multiplier (φ k + 1) + method.multiplierDirection (φ k + 1)‖ +
              ‖method.multiplierDirection (φ k + 1)‖ := by
                simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
                  norm_sub_le
                    (method.multiplier (φ k + 1) + method.multiplierDirection (φ k + 1))
                    (method.multiplierDirection (φ k + 1))
      _ ≤ shiftedBound + directionBound := by
            linarith [hShiftedBound k, hDirectionBound k]
  exact hMultiplierNotFrequentlyBounded hFrequentlyBounded

end
