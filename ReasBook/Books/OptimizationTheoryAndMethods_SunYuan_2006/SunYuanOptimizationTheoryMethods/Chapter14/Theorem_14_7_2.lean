/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.CompactSupportBound
import SunYuanOptimizationTheoryMethods.Chapter14.Corollary_14_7_3

noncomputable section

open Filter
open scoped SunYuanFirstOrder Matrix.Norms.L2Operator

section

variable {n m : ℕ}

private abbrev Point (n : ℕ) := Chapter14.Point n
private abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
private abbrev Method (n m : ℕ) := CompositeNonsmoothTrustRegionMethod n m l2Norm

/-- Helper for Chapter14 Theorem 14.7.2: the explicit no-stop hypothesis forces every positive
stage into the Step-2 continuation branch. -/
lemma continuesAt_of_nostop
    (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    {k : ℕ} (hk : 1 ≤ k) :
    method.continuesAt k := by
  -- The Step-2 stopping test is the only alternative to continuation at a positive stage.
  rw [method.continuesAt_iff]
  exact lt_of_not_ge (by simpa [method.stopsAt_iff] using h_nostop k hk)

/-- For each accepted step, its base point and endpoint are both iterates.
The affine model value lies in the continuous image of a compact product,
also for an arbitrarily long succession of rejected steps. -/
theorem CompositeNonsmoothTrustRegionMethod.bounded_multiplier_stage
    (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k, ‖method.multiplier k‖ ≤ K := by
  let s := closure (Set.range method.iterate)
  have hs : IsCompact s := h_bounded.isCompact_closure
  let F := method.problem.smoothMap
  let H := method.problem.outerFunction
  let L (q : Point n × Point n) := F q.1 + fderiv ℝ F q.1 (q.2 - q.1)
  have hf : ContDiff ℝ 1 F := method.problem.smoothMap_contDiff
  have hL : Continuous L :=
    (hf.continuous.comp continuous_fst).add
      (((hf.continuous_fderiv (by norm_num)).comp continuous_fst).clm_apply
        (continuous_snd.sub continuous_fst))
  have hH : Continuous H :=
    continuousOn_univ.mp (method.problem.outerFunction_convex.continuousOn isOpen_univ)
  obtain ⟨K, hK, hbound⟩ := ((hs.prod hs).image hL).exists_bound_affine_support hH
  have hmem (i : ℕ) : method.iterate i ∈ s := subset_closure (Set.mem_range_self i)
  refine ⟨max ‖method.initialMultiplier‖ K, hK.trans (le_max_right _ _), ?_⟩
  intro j
  induction j with
  | zero => rw [method.multiplier_zero]; exact le_max_left _ _
  | succ j ih =>
    have hk : 1 ≤ j + 1 := Nat.succ_pos _
    have hc := continuesAt_of_nostop method h_nostop hk
    rcases lt_or_ge 0 (method.reductionRatioAt (j + 1)) with hr | hr
    · have hx := method.iterate_succ_eq_trialPointAt_of_positive_ratio hk hc hr
      rw [method.trialPointAt_eq] at hx
      have hsub := (method.acceptedStepMultiplier_at hk hc hr).1
      let y := compositeNonsmoothTrialValue method.problem (method.iterate (j+1))
        (method.direction (j+1))
      have hy : y ∈ L '' (s ×ˢ s) := by
        refine ⟨(method.iterate (j+1), method.iterate (j+1+1)), ⟨hmem _, hmem _⟩, ?_⟩
        simp only [L, hx, add_sub_cancel_left]
        rfl
      have hlin := hbound y hy (InnerProductSpace.toDual ℝ (Chapter14.Point m)
        (method.multiplier (j + 1))) ((Chapter14.isSubgradientAt_iff _ _ _).mp hsub)
      rw [(InnerProductSpace.toDual ℝ (Chapter14.Point m)).norm_map] at hlin
      exact hlin.trans (le_max_right _ _)
    · rw [method.multiplier_eq_prev_of_nonpositive_ratio hk hc hr]
      exact ih

/-- Helper for Chapter14 Theorem 14.7.2: every recorded trust-region step is feasible for the
current radius, so the Euclidean norm of `d_k` is bounded by `Δ_k`. -/
private lemma direction_norm_le_trustRegionRadius
    (method : Method n m) {k : ℕ} (hk : 1 ≤ k) :
    ‖method.direction k‖ ≤ method.trustRegionRadius k := by
  rcases
      (isCompositeNonsmoothTrustRegionSolution_iff
        l2Norm
        method.problem
        (method.iterate k)
        (method.hessianApproximationAt k)
        (method.trustRegionRadius k)
        (method.direction k)).1
        (method.direction_subproblem_solution_at hk) with
    ⟨hfeas, _⟩
  -- Unpack the trust-region feasibility condition from the stored subproblem solution.
  simpa [l2Norm, lpNorm] using hfeas

/-- Helper for Chapter14 Theorem 14.7.2: every closed ball around the candidate cluster point
supports uniform operator-norm bounds on the component Hessians `∇² f_i`. -/
private lemma componentHessian_norm_bounded_onClosedBall
    (method : Method n m) (xStar : Point n) (r : ℝ) :
    ∃ H : Fin m → ℝ,
      (∀ i, 0 ≤ H i) ∧
        ∀ x ∈ Metric.closedBall xStar r,
          ∀ i, ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x‖ ≤ H i := by
  classical
  have hbound :
      ∀ i : Fin m,
        ∃ Hi, 0 ≤ Hi ∧
          ∀ x ∈ Metric.closedBall xStar r,
            ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x‖ ≤ Hi := by
    intro i
    let fi : Point n → ℝ := fun y ↦ method.problem.smoothMap y i
    have hGradContDiff :
        ContDiffOn ℝ 1 (gradient fi) Set.univ := by
      have hFDerivContDiff :
          ContDiffOn ℝ 1 (fderiv ℝ fi) Set.univ := by
        -- Each coordinate map `f_i` is globally `C²`, so its derivative is globally `C¹`.
        simpa [fi] using
          (method.component_contDiff i).contDiffOn.fderiv_of_isOpen isOpen_univ (by norm_num)
      -- Rewrite `gradient fi` through the Euclidean Riesz map before differentiating once more.
      change
        ContDiffOn ℝ 1
          (fun z ↦ (InnerProductSpace.toDual ℝ (Point n)).symm (fderiv ℝ fi z))
          Set.univ
      exact (InnerProductSpace.toDual ℝ (Point n)).symm.contDiff.comp_contDiffOn hFDerivContDiff
    have hcont_ball :
        ContinuousOn
          (fun x : Point n ↦ fderiv ℝ (gradient fi) x)
          (Metric.closedBall xStar r) := by
      -- Once `gradient fi` is `C¹`, its derivative field is continuous on every closed ball.
      exact
        (hGradContDiff.continuousOn_fderiv_of_isOpen isOpen_univ le_rfl).mono
          (by intro x hx; simp)
    rcases (isCompact_closedBall xStar r).exists_bound_of_continuousOn hcont_ball with
      ⟨H0, hH0⟩
    refine ⟨max H0 0, le_max_right _ _, ?_⟩
    intro x hx
    have hNormEq :
        ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x‖ =
          ‖fderiv ℝ (gradient fi) x‖ := by
      -- The Chapter 3 Hessian matrix owner and the derivative of the gradient coincide on
      -- Euclidean space, and their operator norms agree under the matrix/linear-map bridge.
      have hCLM :
          (Matrix.toEuclideanCLM :
              MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
            (hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x) =
            fderiv ℝ (gradient fi) x := by
        -- Rewrite the Hessian matrix through the canonical Chapter 3 `hessianAt` owner once.
        rw [toEuclideanCLM_hessianMatrixAt, hessianAt]
      calc
        ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x‖ =
            ‖(Matrix.toEuclideanCLM :
                MatrixN n ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x)‖ := by
              simpa using
                (Matrix.l2_opNorm_toEuclideanCLM
                  (hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x)).symm
        _ = ‖fderiv ℝ (gradient fi) x‖ := by rw [hCLM]
    calc
      ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x‖
          = ‖fderiv ℝ (gradient fi) x‖ := hNormEq
      _ ≤ H0 := hH0 x hx
      _ ≤ max H0 0 := le_max_left _ _
  let H : Fin m → ℝ := fun i ↦ Classical.choose (hbound i)
  refine ⟨H, ?_, ?_⟩
  · intro i
    -- Each chosen component bound is recorded as nonnegative.
    exact (Classical.choose_spec (hbound i)).1
  · intro x hx i
    -- Recover the pointwise Hessian estimate from the chosen per-component witness.
    exact (Classical.choose_spec (hbound i)).2 x hx

/-- Helper for Chapter14 Theorem 14.7.2: once the convergent subsequence enters a fixed
closed ball around `xStar`, the explicit multiplier-tail bound and the component-Hessian closed
ball bounds give one uniform tail estimate on `‖method.hessianApproximationAt (φ j)‖`. -/
private lemma hessianApproximationNorm_boundedAlongSubseqTail
    (method : Method n m)
    {xStar : Point n} {φ : ℕ → ℕ}
    (hTailHalfBall :
      ∀ᶠ j in atTop, method.iterate (φ j) ∈ Metric.closedBall xStar (1 / 2 : ℝ))
    (hMultiplierTail :
      ∃ K N, 0 ≤ K ∧ ∀ j ≥ N, ‖method.multiplier (φ j - 1)‖ ≤ K)
    (hHessianBall :
      ∃ H : Fin m → ℝ,
        (∀ i, 0 ≤ H i) ∧
          ∀ x ∈ Metric.closedBall xStar (1 : ℝ),
            ∀ i, ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i) x‖ ≤ H i) :
    ∃ M N, 0 ≤ M ∧ ∀ j ≥ N, ‖method.hessianApproximationAt (φ j)‖ ≤ M := by
  rcases hMultiplierTail with ⟨K, N0, hK_nonneg, hK⟩
  rcases hHessianBall with ⟨H, hH_nonneg, hH⟩
  rcases Filter.eventually_atTop.1 hTailHalfBall with ⟨N1, hN1⟩
  refine ⟨K * ∑ i : Fin m, H i, max N0 N1, ?_, ?_⟩
  · -- The tail constant is a product of nonnegative multiplier and Hessian bounds.
    exact mul_nonneg hK_nonneg (Finset.sum_nonneg fun i _ ↦ hH_nonneg i)
  · intro j hj
    have hj0 : N0 ≤ j := le_trans (le_max_left _ _) hj
    have hj1 : N1 ≤ j := le_trans (le_max_right _ _) hj
    have hx_half : method.iterate (φ j) ∈ Metric.closedBall xStar (1 / 2 : ℝ) :=
      hN1 j hj1
    have hx_one : method.iterate (φ j) ∈ Metric.closedBall xStar (1 : ℝ) :=
      Metric.closedBall_subset_closedBall (show (1 / 2 : ℝ) ≤ 1 by norm_num) hx_half
    -- Rewrite `B_(φ j)` as the weighted component-Hessian sum and bound each summand
    -- separately by the multiplier tail constant and the closed-ball Hessian constant.
    rw [method.hessianApproximationAt_eq]
    calc
      ‖∑ i : Fin m,
          (method.multiplier (φ j - 1)) i •
            hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i)
              (method.iterate (φ j))‖
          ≤ ∑ i : Fin m,
              ‖(method.multiplier (φ j - 1)) i •
                hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i)
                  (method.iterate (φ j))‖ := by
              exact norm_sum_le _ _
      _ = ∑ i : Fin m,
            ‖(method.multiplier (φ j - 1)) i‖ *
              ‖hessianMatrixAt (fun y : Point n ↦ method.problem.smoothMap y i)
                (method.iterate (φ j))‖ := by
            simp [norm_smul]
      _ ≤ ∑ i : Fin m, K * H i := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hcoord :
                ‖(method.multiplier (φ j - 1)) i‖ ≤ ‖method.multiplier (φ j - 1)‖ :=
              by
                simpa using
                  (PiLp.norm_apply_le (method.multiplier (φ j - 1)) i)
            have hcoord' : ‖(method.multiplier (φ j - 1)) i‖ ≤ K :=
              le_trans hcoord (hK j hj0)
            exact mul_le_mul hcoord' (hH _ hx_one i) (norm_nonneg _) hK_nonneg
      _ = K * ∑ i : Fin m, H i := by
            rw [Finset.mul_sum]


/-- For the Hessian formula (14.7.7), bounded iterates already give a uniform
bound. Otherwise choose arbitrarily large Hessians and extract a convergent
subsequence of their base points, where the multiplier and component bounds apply. -/
theorem CompositeNonsmoothTrustRegionMethod.bounded_hessian_stage
    (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ M : ℝ, ∀ k, 1 ≤ k → ‖method.hessianApproximationAt k‖ ≤ M := by
  by_contra! hn
  choose j hj hi using hn
  let a (i : ℕ) := j (i : ℝ)
  obtain ⟨x, -, φ, hφ, ht⟩ := tendsto_subseq_of_bounded h_bounded
    (fun i : ℕ ↦ Set.mem_range_self (f := method.iterate) (a i))
  have hlim : Tendsto (method.iterate ∘ (a ∘ φ)) atTop (nhds x) := ht
  obtain ⟨B, N, -, hB⟩ := hessianApproximationNorm_boundedAlongSubseqTail method
    (φ := a ∘ φ) (xStar := x)
    (hlim.eventually (Metric.closedBall_mem_nhds x (by norm_num)))
    (by
      obtain ⟨K, hK, hm⟩ := method.bounded_multiplier_stage h_nostop h_bounded
      exact ⟨K, 0, hK, fun j _ => hm _⟩)
    (componentHessian_norm_bounded_onClosedBall method x 1)
  obtain ⟨i, hin, hiB⟩ :=
    ((eventually_ge_atTop N).and ((tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop).eventually
      (eventually_gt_atTop B))).exists
  exact (not_lt_of_ge (hB i hin)) (hiB.trans (hi _))

/-- The only way to enlarge the radius is to accept a boundary step.
Thus twice the diameter of the iterate range controls every enlargement. -/
theorem CompositeNonsmoothTrustRegionMethod.bounded_radius_stage
    (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ R : ℝ, ∀ k, 1 ≤ k → method.trustRegionRadius k ≤ R := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp h_bounded
  refine ⟨max (method.trustRegionRadius 1) (4 * B), ?_⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact le_max_left _ _
  | succ k hk ih =>
    have hc := continuesAt_of_nostop method h_nostop hk
    have hf := direction_norm_le_trustRegionRadius method hk
    have he : l2Norm (method.direction k).ofLp = ‖method.direction k‖ := by
      simp [l2Norm, lpNorm]
    rw [method.trustRegionRadius_succ_eq hk hc, he]
    split
    · exact (show ‖method.direction k‖ / 4 ≤ method.trustRegionRadius k by
        linarith [norm_nonneg (method.direction k)]).trans ih
    split
    next h =>
      have ha : 0 < method.reductionRatioAt k := lt_trans (by norm_num) h.1
      have hx := method.iterate_succ_eq_trialPointAt_of_positive_ratio hk hc ha
      rw [method.trialPointAt_eq] at hx
      have hd : method.direction k = method.iterate (k + 1) - method.iterate k := by
        rw [hx, add_sub_cancel_left]
      rw [← h.2, hd]
      exact (show 2 * ‖method.iterate (k + 1) - method.iterate k‖ ≤ 4 * B by
        linarith [norm_sub_le (method.iterate (k + 1)) (method.iterate k),
          hB _ (Set.mem_range_self (k + 1)), hB _ (Set.mem_range_self k)]).trans (le_max_right _ _)
    next => exact ih

/-- Forget the Hessian formula (14.7.7) to apply the more general theorem in
the same section. The ratio, trial and accepted multiplier are unchanged. -/
private def generalizedRun (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (R : ℝ) (hr : ∀ k, 1 ≤ k → method.trustRegionRadius k ≤ R) :
    GeneralizedCompositeNonsmoothTrustRegionMethod n m l2Norm where
  problem := method.problem
  componentContDiff := method.componentContDiff
  initialPoint := method.initialPoint
  initialMultiplier := method.initialMultiplier
  initialRadius := method.initialRadius
  epsilon := method.epsilon
  iterate := method.iterate
  multiplier := method.multiplier
  hessianApproximation := method.hessianApproximationAt
  direction := method.direction
  trustRegionRadius := method.trustRegionRadius
  radiusUpperBound := R
  initialRadius_pos := method.initialRadius_pos
  epsilon_nonneg := method.epsilon_nonneg
  iterate_one := method.iterate_one
  multiplier_zero := method.multiplier_zero
  trustRegionRadius_one := method.trustRegionRadius_one
  trustRegionRadius_le_radiusUpperBound := fun hk => hr _ hk
  direction_subproblem_solution := method.direction_subproblem_solution
  predictedReduction_pos := method.predictedReduction_pos
  trustRegionRadius_succ := method.trustRegionRadius_succ
  iterate_succ_of_positive_ratio := method.iterate_succ_of_positive_ratio
  multiplier_of_positive_ratio := method.multiplier_of_positive_ratio
  iterate_succ_of_nonpositive_ratio := method.iterate_succ_of_nonpositive_ratio
  multiplier_of_nonpositive_ratio := method.multiplier_of_nonpositive_ratio
  iterate_tail_eq_of_stop := fun hk hstop _ => False.elim (h_nostop _ hk hstop)
  multiplier_tail_eq_of_stop := fun hk hstop _ => False.elim (h_nostop _ hk hstop)
  trustRegionRadius_tail_eq_of_stop := fun hk hstop _ => False.elim (h_nostop _ hk hstop)

/-- Theorem 14.7.2 for an infinite run of Algorithm 14.7.1.
No radius bound or post-termination continuation is assumed. -/
theorem compositeNonsmoothTrustRegion_exists_stationaryAccumulationPoint
    (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (method.iterate ∘ φ) atTop (nhds xStar) ∧
        IsClarkeStationaryPoint method.problem xStar := by
  obtain ⟨R, hr⟩ := method.bounded_radius_stage h_nostop h_bounded
  exact (generalizedRun method h_nostop R hr).stationaryAccumulationPoint_of_bounded
    (method.bounded_hessian_stage h_nostop h_bounded) h_nostop h_bounded

/-- The same assertion expressed with the Chapter 5 subsequence predicate. -/
theorem compositeNonsmoothTrustRegion_exists_clarkeStationaryAccumulationPoint
    (method : Method n m)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Point n, HasSubsequenceTendstoTo method.iterate xStar ∧
        IsClarkeStationaryPoint method.problem xStar := by
  obtain ⟨x, φ, hφ, ht, hs⟩ :=
    compositeNonsmoothTrustRegion_exists_stationaryAccumulationPoint method h_nostop h_bounded
  exact ⟨x, ⟨φ, hφ, ht⟩, hs⟩

end
