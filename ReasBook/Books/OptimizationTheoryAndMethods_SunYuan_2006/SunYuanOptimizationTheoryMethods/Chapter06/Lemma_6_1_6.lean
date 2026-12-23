/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1
import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6.Neighborhood
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6.Stage

noncomputable section

open Filter

variable {n : ℕ}

-- Local declaration justification (source-local notation): this source-facing
-- item is stated entirely in the fixed ambient trust-region space
-- `EuclideanSpace ℝ (Fin n)`, and a local alias keeps the formulas readable
-- without creating a new reusable ambient-space name in the public API.
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Domain-style sampling for this model-error lemma:
-- * `TrustRegionAlgorithm` in `Algorithm_6_1_1` is the Chapter 6 owner of the iteration data,
--   and the stage-`k` quadratic model is the derived owner `A.subproblem k`.
-- * `TrustRegionSubproblem.actualReduction` and `TrustRegionSubproblem.predictedReduction` in
--   `Definition_6_1_extra_1` are the canonical Chapter 6 owners for the trust-region agreement
--   numerator, so the model-error lemma should use that owner surface rather than a parallel
--   expanded difference `f (x_k + s_k) - q^(k) (s_k)`.
-- * `TrustRegionAssumptionA0` in `Assumption_6_1_extra_2` is the Chapter 6 Assumption `(A₀)`
--   owner used by the source-facing labeled theorem.
-- * `TrustRegionAssumptionA0.hessianBound_nonneg` is the canonical derived API extracting the
--   nonnegative uniform Hessian-operator-norm bound from the base `(A₀)` package.
-- * The Chapter 1 / mathlib remainder owner relevant here is the first-order differentiability
--   remainder `HasFDerivAt.isLittleO`, not the convex-segment Hölder/Lipschitz owner used for
--   stronger remainder estimates on convex sets.
-- This theorem is therefore source-facing over the Chapter 6 algorithm owner
-- `TrustRegionAlgorithm`, so the quantified stages are genuine textbook
-- pre-termination iterations rather than arbitrary indices of a raw totalized
-- sequence, and the Chapter 6 reduction owners remain the core owners with no
-- parallel local wrapper around the quadratic model.

namespace TrustRegionAlgorithm

/-- Helper for the Chapter 6 model-error bound: expanding the
actual-versus-predicted reduction error
splits it into the first-order linearization remainder and the quadratic model term. -/
lemma modelAgreementError_le_linearizationError_add_quadraticTerm
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f) (k : ℕ) :
    |TrustRegionSubproblem.actualReduction (A k) f (A.s k) -
        (A.subproblem k).predictedReduction (A.s k)| ≤
      |f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k)| +
        |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := by
  -- Expand the canonical Chapter 6 owners before applying the triangle inequality.
  have hsplit :
      TrustRegionSubproblem.actualReduction (A k) f (A.s k) -
          (A.subproblem k).predictedReduction (A.s k) =
        -(f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k)) +
          ((1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))) := by
    simp [TrustRegionSubproblem.actualReduction_eq_sub, TrustRegionSubproblem.predictedReduction_eq,
      A.subproblem_apply_eq]
    ring
  calc
    |TrustRegionSubproblem.actualReduction (A k) f (A.s k) -
        (A.subproblem k).predictedReduction (A.s k)|
        =
          |-(f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k)) +
              ((1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k)))| := by
            rw [hsplit]
    _ ≤ |-(f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k))| +
          |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| :=
      abs_add_le _ _
    _ = |f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k)| +
          |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := by
      rw [abs_neg]

/-- Helper for the Chapter 6 model-error bound: a uniform bound on the subproblem
Hessian operator norms controls the quadratic model term by
`(1 / 2) * hessianBound * ‖s_k‖^2`. -/
lemma quadraticModelMatrixTerm_bound
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {hessianBound : ℝ}
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ hessianBound)
    (k : ℕ) :
    |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| ≤
      (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) := by
  let T : Point →L[ℝ] Point :=
    (Matrix.toEuclideanCLM :
      Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (A.B k)
  have hinner :
      dotProduct (A.s k) ((A.B k).mulVec (A.s k)) = inner ℝ (A.s k) (T (A.s k)) := by
    simpa [T] using (Matrix.inner_toEuclideanCLM (A.B k) (A.s k) (A.s k)).symm
  have hnorm_sq_nonneg : 0 ≤ ‖A.s k‖ ^ (2 : ℕ) := by
    positivity
  have hdot_le :
      |dotProduct (A.s k) ((A.B k).mulVec (A.s k))| ≤
        hessianBound * ‖A.s k‖ ^ (2 : ℕ) := by
    calc
      |dotProduct (A.s k) ((A.B k).mulVec (A.s k))|
          = |inner ℝ (A.s k) (T (A.s k))| := by
              rw [hinner]
      _ ≤ ‖A.s k‖ * ‖T (A.s k)‖ := by
            simpa using abs_real_inner_le_norm (A.s k) (T (A.s k))
      _ ≤ ‖A.s k‖ * (‖T‖ * ‖A.s k‖) := by
            exact mul_le_mul_of_nonneg_left (T.le_opNorm (A.s k)) (norm_nonneg _)
      _ = ‖T‖ * ‖A.s k‖ ^ (2 : ℕ) := by
            ring
      _ = (A.subproblem k).hessianOperatorNorm * ‖A.s k‖ ^ (2 : ℕ) := by
            simp [T, TrustRegionAlgorithm.subproblem, TrustRegionSubproblem.hessianOperatorNorm_eq,
              Matrix.l2_opNorm_toEuclideanCLM]
      _ ≤ hessianBound * ‖A.s k‖ ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right (hhessian k) hnorm_sq_nonneg
  have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by
    norm_num
  have habs_mul :
      |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| =
        (1 / 2 : ℝ) * |dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := by
    calc
      |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))|
          = |(1 / 2 : ℝ)| * |dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := by
              rw [abs_mul]
      _ = (1 / 2 : ℝ) * |dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := by
            rw [abs_of_nonneg hhalf_nonneg]
  -- Multiply the operator-norm estimate by the nonnegative scalar `1 / 2`.
  calc
    |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))|
        = (1 / 2 : ℝ) * |dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := habs_mul
    _ ≤ (1 / 2 : ℝ) * (hessianBound * ‖A.s k‖ ^ (2 : ℕ)) := by
          gcongr
    _ = (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) := by
          ring

/-- Helper for the Chapter 6 model-error bound: an active successful iteration
strictly decreases the objective value because the actual reduction is positive. -/
private lemma objective_strictDecrease_of_activeSuccessful
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {k : ℕ} (hk : A.activeAt k) (hSuccessful : A.successfulAt k) :
    f (A.x (k + 1)) < f (A.x k) := by
  -- Positive predicted reduction and the successful-ratio inequality force positive actual
  -- reduction, which is exactly strict objective decrease after unpacking the iterate update.
  have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
    A.predictedReduction_pos_of_activeAt k hk
  have hActualLower :
      A.η1 * (A.subproblem k).predictedReduction (A.s k) ≤
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    have hSuccessful' :
        A.η1 ≤
          TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
            (A.subproblem k).predictedReduction (A.s k) := by
      simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.successfulAt,
        A.ratio_eq k hk, TrustRegionSubproblem.reductionRatio_eq] using hSuccessful
    exact (le_div_iff₀ hPredPos).mp hSuccessful'
  have hActualPos :
      0 < TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) := by
    exact lt_of_lt_of_le (mul_pos A.eta1_pos hPredPos) hActualLower
  have hxSucc : A.x (k + 1) = A.x k + A.s k := by
    rw [A.iterate_update k hk]
    exact if_pos hSuccessful
  have hDrop : f (A.x k + A.s k) < f (A.x k) := by
    simpa [TrustRegionSubproblem.actualReduction_eq_sub, sub_pos] using hActualPos
  simpa [hxSucc] using hDrop

/-- Helper for the Chapter 6 model-error bound: every iterate in an all-active prefix stays in the
canonical lower level set anchored at `A.x0`. -/
lemma iterate_mem_lowerLevelSetOn_of_allActivePrefix
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {k j : ℕ} (hjk : j ≤ k)
    (hStage : ∀ i : ℕ, i ≤ k → A.activeAt i) :
    A.x j ∈ lowerLevelSetOn Set.univ f A.x0 := by
  induction j generalizing k with
  | zero =>
      -- The initial iterate is the anchor point of the lower level set.
      rw [A.x_zero, mem_lowerLevelSetOn]
      simp
  | succ j ih =>
      have hjle : j ≤ k := Nat.le_of_succ_le hjk
      have hjActive : A.activeAt j := hStage j hjle
      have ihPrev :
          A.x j ∈ lowerLevelSetOn Set.univ f A.x0 :=
        ih (Nat.le_refl j) (fun i hi ↦ hStage i (le_trans hi hjle))
      by_cases hSuccessful : A.successfulAt j
      · -- Accepted active steps strictly lower the objective, so lower-level-set membership
        -- propagates to the next iterate.
        have hDecrease :
            f (A.x (j + 1)) < f (A.x j) :=
          A.objective_strictDecrease_of_activeSuccessful hjActive hSuccessful
        rw [mem_lowerLevelSetOn] at ihPrev ⊢
        constructor
        · simp
        · exact le_trans (le_of_lt hDecrease) ihPrev.2
      · -- Rejected active steps keep the iterate fixed, so the previous membership survives.
        have hxSucc : A.x (j + 1) = A.x j := by
          rw [A.iterate_update j hjActive]
          exact if_neg hSuccessful
        simpa [hxSucc] using ihPrev

/-- Helper for the Chapter 6 model-error bound: any iterate in an all-active
prefix has objective value at most the initial objective value. -/
lemma objective_le_initial_of_allActivePrefix
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {k j : ℕ} (hjk : j ≤ k)
    (hStage : ∀ i : ℕ, i ≤ k → A.activeAt i) :
    f (A.x j) ≤ f A.x0 := by
  -- This is exactly the second component of the lower-level-set membership bridge proved above.
  simpa [mem_lowerLevelSetOn] using
    (A.iterate_mem_lowerLevelSetOn_of_allActivePrefix hjk hStage).2

/-- Helper predicate for the stagewise part of the Chapter 6 quadratic
model-agreement estimate: at each textbook stage, the actual-versus-predicted
reduction error is bounded by the quadratic model term plus a lower-order
remainder. The ambient `C¹` closure-neighborhood regularity needed for the
uniform remainder owner is carried by the theorem-level assumption package,
rather than restated as a per-stage antecedent. -/
abbrev HasQuadraticModelErrorControl
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hessianBound : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    A.textbookStageAt k →
    |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
        (A.subproblem k).predictedReduction (A.s k)| ≤
      (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) +
        (C ‖A.s k‖) * ‖A.s k‖

/-- Helper predicate for the local-in-step-size form of the Chapter 6 quadratic
model-agreement estimate: once the step is restricted to a sufficiently small
uniform threshold, the stagewise actual-versus-predicted reduction error is
controlled by the quadratic term plus the lower-order remainder
`(C ‖s_k‖) * ‖s_k‖`. -/
abbrev HasLocalQuadraticModelErrorControl
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (stepThreshold hessianBound : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ k : ℕ,
    A.textbookStageAt k →
    ‖A.s k‖ < stepThreshold →
    |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
        (A.subproblem k).predictedReduction (A.s k)| ≤
      (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) +
        (C ‖A.s k‖) * ‖A.s k‖

/-- Helper predicate packaging the source-faithful witness data for the local
quadratic model-agreement estimate: after choosing a nonnegative uniform
Hessian bound, one still needs a remainder function tending to zero and a
positive uniform step threshold on which the stagewise estimate holds. -/
abbrev HasLocalQuadraticModelErrorWitness
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    (hessianBound : ℝ) : Prop :=
  ∃ C : ℝ → ℝ,
    Tendsto C (nhds 0) (nhds 0) ∧
      ∃ stepThreshold : ℝ,
        0 < stepThreshold ∧
          A.HasLocalQuadraticModelErrorControl stepThreshold hessianBound C

/-- Helper for sun_yuan_otm_ch06_lemma_6_1_6_0309: on the compact closure of the anchored lower
level set, the `C¹` neighborhood hypothesis yields a stage-uniform small-step bound for the
first-order linearization remainder. -/
private lemma exists_linearizationError_smallStep_bound
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s] :
    ∀ ε > 0, ∃ stepThreshold : ℝ, 0 < stepThreshold ∧
      ∀ k : ℕ, A.textbookStageAt k → ‖A.s k‖ < stepThreshold →
        |f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k)| ≤
          ε * ‖A.s k‖ := by
  intro ε hε
  let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
  let hModel :
      TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s := inferInstance
  let K : Set Point := closure (lowerLevelSetOn Set.univ f A.x0)
  rcases hModel.exists_closureTrialNeighborhood with
    ⟨trialNeighborhood, hOpen, hClosureSubset, hC1⟩
  have hKCompact : IsCompact K := by
    simpa [K] using hA0.levelSet_bounded.isCompact_closure
  -- Choose one compact tube that stays inside the open `C¹` neighborhood from the companion
  -- assumption, so every sufficiently small trust-region ball lives in a domain with uniform
  -- gradient control.
  obtain ⟨δDom, hδDom_pos, hδDom_subset⟩ :=
    hKCompact.exists_cthickening_subset_open hOpen hClosureSubset
  let tube : Set Point := Metric.cthickening δDom K
  have hTubeCompact : IsCompact tube := by
    simpa [tube] using hKCompact.cthickening
  have hTubeSubset : tube ⊆ trialNeighborhood := by
    simpa [tube] using hδDom_subset
  have hFDerivCont : ContinuousOn (fderiv ℝ f) trialNeighborhood := by
    exact hC1.continuousOn_fderiv_of_isOpen hOpen le_rfl
  have hGradCont : ContinuousOn (gradient f) tube := by
    have hGradContTrial : ContinuousOn (gradient f) trialNeighborhood := by
      change ContinuousOn
        (fun z ↦ (InnerProductSpace.toDual ℝ Point).symm (fderiv ℝ f z))
        trialNeighborhood
      exact (InnerProductSpace.toDual ℝ Point).symm.continuous.comp_continuousOn hFDerivCont
    exact hGradContTrial.mono fun _ hz ↦ hTubeSubset hz
  have hGradUniform : UniformContinuousOn (gradient f) tube :=
    hTubeCompact.uniformContinuousOn_of_continuous hGradCont
  -- Uniform continuity on the compact tube turns the source "arbitrarily small by shrinking the
  -- step" clause into one global step threshold.
  rcases (Metric.uniformContinuousOn_iff_le.mp hGradUniform) ε hε with
    ⟨δUC, hδUC_pos, hδUC_spec⟩
  let stepThreshold : ℝ := min δDom δUC
  have hstepPos : 0 < stepThreshold := by
    dsimp [stepThreshold]
    exact lt_min hδDom_pos hδUC_pos
  refine ⟨stepThreshold, hstepPos, ?_⟩
  intro k hkStage hkStep
  have hxLevel :
      A.x k ∈ lowerLevelSetOn Set.univ f A.x0 :=
    A.iterate_mem_lowerLevelSetOn_of_allActivePrefix (le_rfl) hkStage
  have hxK : A.x k ∈ K := subset_closure hxLevel
  have hxTube : A.x k ∈ tube := Metric.self_subset_cthickening K hxK
  have hball_subset_tube :
      Metric.closedBall (A.x k) ‖A.s k‖ ⊆ tube := by
    intro z hz
    have hz_dist : dist z (A.x k) ≤ ‖A.s k‖ := by
      simpa [Metric.mem_closedBall] using hz
    have hz_dom : dist z (A.x k) ≤ δDom := by
      exact le_trans hz_dist <| le_trans (le_of_lt hkStep) <| by
        dsimp [stepThreshold]
        exact min_le_left _ _
    exact Metric.mem_cthickening_of_dist_le z (A.x k) δDom K hxK hz_dom
  have hGradAtBase : gradient f (A.x k) = A.g k := by
    simpa using (A.hasGradientAt k).gradient
  have hHasFDerivWithin :
      ∀ z ∈ Metric.closedBall (A.x k) ‖A.s k‖,
        HasFDerivWithinAt f
          (InnerProductSpace.toDual ℝ Point (gradient f z))
          (Metric.closedBall (A.x k) ‖A.s k‖) z := by
    intro z hz
    have hzTube : z ∈ tube := hball_subset_tube hz
    have hzDiff :
        DifferentiableAt ℝ f z :=
      (hC1.contDiffAt (hOpen.mem_nhds (hTubeSubset hzTube))).differentiableAt (by norm_num)
    exact hzDiff.hasGradientAt.hasFDerivAt.hasFDerivWithinAt
  have hDerivBound :
      ∀ z ∈ Metric.closedBall (A.x k) ‖A.s k‖,
        ‖InnerProductSpace.toDual ℝ Point (gradient f z) -
            InnerProductSpace.toDual ℝ Point (A.g k)‖ ≤ ε := by
    intro z hz
    have hzTube : z ∈ tube := hball_subset_tube hz
    have hz_dist : dist z (A.x k) ≤ δUC := by
      have hz_ball : dist z (A.x k) ≤ ‖A.s k‖ := by
        simpa [Metric.mem_closedBall] using hz
      exact le_trans hz_ball <| le_trans (le_of_lt hkStep) <| by
        dsimp [stepThreshold]
        exact min_le_right _ _
    have hgrad_dev :
        ‖gradient f z - gradient f (A.x k)‖ ≤ ε := by
      simpa [dist_eq_norm] using hδUC_spec z hzTube (A.x k) hxTube hz_dist
    have hgrad_dev' :
        ‖gradient f z - A.g k‖ ≤ ε := by
      simpa [hGradAtBase] using hgrad_dev
    have hdual_dev :
        ‖InnerProductSpace.toDual ℝ Point (gradient f z - A.g k)‖ ≤ ε := by
      rw [(InnerProductSpace.toDual ℝ Point).norm_map]
      exact hgrad_dev'
    have htoDual_sub :
        InnerProductSpace.toDual ℝ Point (gradient f z - A.g k) =
          InnerProductSpace.toDual ℝ Point (gradient f z) -
            InnerProductSpace.toDual ℝ Point (A.g k) := by
      exact
        (InnerProductSpace.toDual ℝ Point).map_sub
          (gradient f z) (A.g k)
    rw [← htoDual_sub]
    exact hdual_dev
  have hx_mem : A.x k ∈ Metric.closedBall (A.x k) ‖A.s k‖ := by
    simp [Metric.mem_closedBall]
  have hstep_mem : A.x k + A.s k ∈ Metric.closedBall (A.x k) ‖A.s k‖ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp [sub_eq_add_neg, add_assoc]
  -- Apply the convex closed-ball remainder estimate with the base derivative frozen at `x_k`,
  -- then rewrite that derivative as the source linear term `g_kᵀ s_k`.
  have hremainder :=
    (convex_closedBall (A.x k) ‖A.s k‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (f := f)
      (f' := fun z ↦ InnerProductSpace.toDual ℝ Point (gradient f z))
      (x := A.x k)
      (y := A.x k + A.s k)
      (φ := InnerProductSpace.toDual ℝ Point (A.g k))
      hHasFDerivWithin
      hDerivBound
      hx_mem
      hstep_mem
  have hremainder' :
      |f (A.x k + A.s k) - f (A.x k) - inner ℝ (A.g k) (A.s k)| ≤
        ε * ‖A.s k‖ := by
    simpa [InnerProductSpace.toDual_apply_apply, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      using hremainder
  have hinner_eq_dot :
      inner ℝ (A.g k) (A.s k) = dotProduct (A.g k) (A.s k) := by
    calc
      _ = inner ℝ (A.s k) (A.g k) := by rw [real_inner_comm]
      _ = dotProduct (A.g k) (A.s k) := by
            simpa using
              (EuclideanSpace.inner_eq_star_dotProduct (𝕜 := ℝ) (A.s k) (A.g k))
  simpa [hinner_eq_dot] using hremainder'

/-- Chapter06 Lemma 6.1.6: let Chapter 6 Assumption `(A₀)` hold for
Algorithm `6.1.1`, together with the source-faithful hidden regularity
packaged in the shared model-error neighborhood companion assumption
`TrustRegionAssumptionA0ModelErrorNeighborhood`, namely that `f` is `C¹`
on an open neighborhood of the closure of the anchored lower level set. Then there exist a
uniform `hessianBound ≥ 0`, a remainder function `C : ℝ → ℝ` with
`Filter.Tendsto C (nhds 0) (nhds 0)`, and a positive step threshold such that,
at each textbook stage `k` whose step satisfies `‖s_k‖ < stepThreshold`, the
canonical actual-versus-predicted model agreement bound
`(1 / 2) * hessianBound * ‖s_k‖^2 + (C ‖s_k‖) * ‖s_k‖` holds. This makes the
source's "arbitrarily small by restricting the size of `s_k`" clause explicit
instead of overgeneralizing to every stage with no small-step restriction. The
stage quantifier remains routed through the named bridge `A.textbookStageAt k`
rather than the raw prefix predicate `∀ j ≤ k, A.activeAt j`. -/
theorem trustRegionQuadraticModelErrorBound
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s] :
    ∃ hessianBound : ℝ,
      0 ≤ hessianBound ∧
        A.HasLocalQuadraticModelErrorWitness hessianBound := by
  classical
  let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
  rcases hA0.hessianOperatorNorm_bounded with ⟨rawHessianBound, hrawHessianBound⟩
  let hessianBound : ℝ := max rawHessianBound 0
  have hhessianBound_nonneg : 0 ≤ hessianBound := by
    simp [hessianBound]
  have hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ hessianBound := by
    intro k
    exact le_trans (hrawHessianBound k) (le_max_left _ _)
  obtain ⟨stepThreshold, hstepPos, hLinearUnit⟩ :=
    A.exists_linearizationError_smallStep_bound 1 zero_lt_one
  let linearizationError : ℕ → ℝ := fun k ↦
    |f (A.x k + A.s k) - f (A.x k) - dotProduct (A.g k) (A.s k)|
  let normalizedError : ℕ → ℝ := fun k ↦
    if hs : A.s k = 0 then 0 else linearizationError k / ‖A.s k‖
  let errorRange : ℝ → Set ℝ := fun t ↦
    Set.range fun k : ℕ ↦
      if 0 ≤ t ∧ A.textbookStageAt k ∧ ‖A.s k‖ ≤ t then normalizedError k else 0
  let C : ℝ → ℝ := fun t ↦ if ht : t < stepThreshold then sSup (errorRange t) else 0
  have hnormalized_nonneg : ∀ k : ℕ, 0 ≤ normalizedError k := by
    intro k
    by_cases hs : A.s k = 0
    · simp [normalizedError, hs]
    · have hnormPos : 0 < ‖A.s k‖ := norm_pos_iff.mpr hs
      simpa [normalizedError, hs] using div_nonneg (abs_nonneg _) hnormPos.le
  have hnormalized_mul :
      ∀ k : ℕ, linearizationError k ≤ normalizedError k * ‖A.s k‖ := by
    intro k
    by_cases hs : A.s k = 0
    · simp [linearizationError, normalizedError, hs]
    · have hnormPos : 0 < ‖A.s k‖ := norm_pos_iff.mpr hs
      have hmul :
          normalizedError k * ‖A.s k‖ = linearizationError k := by
        calc
          normalizedError k * ‖A.s k‖
              = (linearizationError k / ‖A.s k‖) * ‖A.s k‖ := by
                  simp [normalizedError, hs]
          _ = linearizationError k := by
                field_simp [hnormPos.ne']
      simp [hmul]
  have hnormalized_le_of_linear_bound :
      ∀ {ε δ : ℝ} (hε : 0 < ε)
        (hδbound :
          ∀ k : ℕ, A.textbookStageAt k → ‖A.s k‖ < δ →
            linearizationError k ≤ ε * ‖A.s k‖)
        {k : ℕ}, A.textbookStageAt k → ‖A.s k‖ < δ → normalizedError k ≤ ε := by
    intro ε δ hε hδbound k hkStage hkSmall
    by_cases hs : A.s k = 0
    · simp [normalizedError, hs, hε.le]
    · have hnormPos : 0 < ‖A.s k‖ := norm_pos_iff.mpr hs
      have hratio :
          linearizationError k / ‖A.s k‖ ≤ ε := by
        exact (div_le_iff₀ hnormPos).2 <| by simpa [mul_comm] using hδbound k hkStage hkSmall
      simpa [normalizedError, hs] using hratio
  have hRangeBdd :
      ∀ {t : ℝ}, t < stepThreshold → BddAbove (errorRange t) := by
    intro t ht
    refine ⟨1, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hkCond : 0 ≤ t ∧ A.textbookStageAt k ∧ ‖A.s k‖ ≤ t
    · have hkSmall : ‖A.s k‖ < stepThreshold := lt_of_le_of_lt hkCond.2.2 ht
      have hkBound :
          normalizedError k ≤ 1 :=
        hnormalized_le_of_linear_bound zero_lt_one hLinearUnit hkCond.2.1 hkSmall
      simpa [errorRange, hkCond] using hkBound
    · simp [hkCond]
  have hC_tendsto : Tendsto C (nhds 0) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδPos, hδbound⟩ :=
      A.exists_linearizationError_smallStep_bound (ε / 2) (by linarith)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hstepPos hδPos)] with t ht
    have htAbs : |t| < min stepThreshold δ := by
      simpa [Real.dist_eq] using ht
    have htStep : t < stepThreshold := by
      exact lt_of_le_of_lt (le_abs_self t) (lt_of_lt_of_le htAbs (min_le_left _ _))
    have hmaxδ : max t 0 < δ := by
      refine max_lt_iff.mpr ?_
      constructor
      · exact lt_of_le_of_lt (le_abs_self t) (lt_of_lt_of_le htAbs (min_le_right _ _))
      · exact hδPos
    have hRangeSup_le : sSup (errorRange t) ≤ ε / 2 := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨k, rfl⟩
      by_cases hkCond : 0 ≤ t ∧ A.textbookStageAt k ∧ ‖A.s k‖ ≤ t
      · have htδ : t < δ := by
          have : max t 0 = t := max_eq_left hkCond.1
          simpa [this] using hmaxδ
        have hkSmall : ‖A.s k‖ < δ := lt_of_le_of_lt hkCond.2.2 htδ
        have hkBound :
            normalizedError k ≤ ε / 2 :=
          hnormalized_le_of_linear_bound (by linarith) hδbound hkCond.2.1 hkSmall
        simpa [errorRange, hkCond] using hkBound
      · have hhalf_nonneg : 0 ≤ ε / 2 := by linarith
        simpa [hkCond] using hhalf_nonneg
    have hC_nonneg_sup : 0 ≤ sSup (errorRange t) := by
      have hValNonneg :
          0 ≤ if 0 ≤ t ∧ A.textbookStageAt 0 ∧ ‖A.s 0‖ ≤ t then normalizedError 0 else 0 := by
        by_cases h0 : 0 ≤ t ∧ A.textbookStageAt 0 ∧ ‖A.s 0‖ ≤ t
        · simpa [h0] using hnormalized_nonneg 0
        · simp [h0]
      exact le_trans hValNonneg <| le_csSup (hRangeBdd htStep) ⟨0, rfl⟩
    have hC_nonneg : 0 ≤ C t := by
      have hCeq : C t = sSup (errorRange t) := by
        simp [C, htStep]
      rw [hCeq]
      exact hC_nonneg_sup
    have hC_le : C t ≤ ε / 2 := by
      have hCeq : C t = sSup (errorRange t) := by
        simp [C, htStep]
      rw [hCeq]
      exact hRangeSup_le
    have hCt_lt : C t < ε := lt_of_le_of_lt hC_le (by linarith)
    simpa [Real.dist_eq, abs_of_nonneg hC_nonneg] using hCt_lt
  refine ⟨hessianBound, hhessianBound_nonneg, C, hC_tendsto, stepThreshold, hstepPos, ?_⟩
  intro k hkStage hkSmall
  have hnorm_le_C :
      normalizedError k ≤ C ‖A.s k‖ := by
    have hMem : normalizedError k ∈ errorRange ‖A.s k‖ := by
      refine ⟨k, ?_⟩
      simp [hkStage, norm_nonneg _]
    have hSup :
        normalizedError k ≤ sSup (errorRange ‖A.s k‖) :=
      le_csSup (hRangeBdd hkSmall) hMem
    have hCeq : C ‖A.s k‖ = sSup (errorRange ‖A.s k‖) := by
      simp [C, hkSmall]
    simpa [hCeq] using hSup
  have hlinear :
      linearizationError k ≤ (C ‖A.s k‖) * ‖A.s k‖ := by
    exact le_trans (hnormalized_mul k) <|
      mul_le_mul_of_nonneg_right hnorm_le_C (norm_nonneg _)
  have hquad :
      |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| ≤
        (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) :=
    A.quadraticModelMatrixTerm_bound hhessian k
  calc
    |TrustRegionSubproblem.actualReduction (A k) f (A.s k) -
        (A.subproblem k).predictedReduction (A.s k)| ≤
        linearizationError k +
          |(1 / 2 : ℝ) * dotProduct (A.s k) ((A.B k).mulVec (A.s k))| := by
            simpa [linearizationError] using
              A.modelAgreementError_le_linearizationError_add_quadraticTerm k
    _ ≤ (C ‖A.s k‖) * ‖A.s k‖ +
          (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) := by
            exact add_le_add hlinear hquad
    _ = (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) +
          (C ‖A.s k‖) * ‖A.s k‖ := by ring

/-- Canonical alias for Chapter06 Lemma 6.1.6: the local small-step
trust-region model-agreement bound proved above. -/
theorem sun_yuan_otm_ch06_lemma_6_1_6_0309
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s] :
    ∃ hessianBound : ℝ,
      0 ≤ hessianBound ∧
        A.HasLocalQuadraticModelErrorWitness hessianBound :=
  trustRegionQuadraticModelErrorBound A

end TrustRegionAlgorithm

#print axioms TrustRegionAlgorithm.sun_yuan_otm_ch06_lemma_6_1_6_0309
