/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_3_3.FirstCorrection
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Regularity
import ReasLib.Optimization.LineSearch.GradientLimit

/-!
# Sun–Yuan, Theorem 11.3.3

Equation (11.3.6) on p. 511 is a limit of zero. Together with (11.3.7)
it supplies a diminishing but nonsummable ratio. The proof below uses
boundedness of the recorded trajectory to localize the Taylor bounds.
-/

open Filter
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace GeneralizedReducedGradientMethod

variable {a b : ℕ}
local notation "Point" => (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
local notation "Method" => @_root_.GeneralizedReducedGradientMethod a b

/-- Equation (11.3.6), with the initial trial lengths before backtracking. -/
def initialStepRatioTendsToZero (A : Method) : Prop :=
  Tendsto (fun k => A.initialStepSize k / ‖A.reducedGradient k‖) atTop (nhds 0)

private theorem initialStepLimits (A : Method)
    (ha : ∀ k, 1 ≤ k → A.active k)
    (hr : A.initialStepRatioTendsToZero)
    {G : ℝ} (hg : ∀ k, 1 ≤ k → ‖A.reducedGradient k‖ ≤ G) :
    Tendsto A.initialStepSize atTop (nhds 0) ∧
    Tendsto (fun k => A.initialStepSize k * ‖A.reducedGradient k‖) atTop (nhds 0) := by
  have hp (k) (hk : 1 ≤ k) := A.initialStepSize_pos k hk (ha _ (by omega))
  unfold initialStepRatioTendsToZero at hr
  have hα : Tendsto A.initialStepSize atTop (nhds 0) := by
    refine squeeze_zero' ((eventually_ge_atTop 1).mono fun k hk => (hp k hk).le) ?_
      (by simpa using hr.mul_const G)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hpos := A.reducedGradientNorm_pos_of_continue hk (ha _ (by omega))
    exact (div_mul_cancel₀ _ hpos.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hg k hk) (div_nonneg (hp k hk).le hpos.le))
  refine ⟨hα, squeeze_zero' ?_ ?_ (by simpa using hα.mul_const G)⟩
  · filter_upwards [eventually_ge_atTop 1] with k hk using mul_nonneg (hp k hk).le (norm_nonneg _)
  · filter_upwards [eventually_ge_atTop 1] with k hk using
      mul_le_mul_of_nonneg_left (hg k hk) (hp k hk).le

/-- The nonbasic trials stay bounded. Continuity bounds the constraint
on their slices, and the inverse bound then controls every first correction. -/
private theorem boundedTubeOfBoundedIterates (A : Method)
    (hc : Continuous A.constraint) (hb : Bornology.IsBounded (Set.range A.iterate))
    (hinv : A.toRun.uniformlyBoundedBasicJacobianInverse)
    (ha : ∀ k, 1 ≤ k → A.active k)
    {M : ℝ} (hm : 0 < M) (hmul : ∀ k, 1 ≤ k → ‖A.multiplier k‖ ≤ M)
    (hs : Tendsto (fun k => A.initialStepSize k * ‖A.reducedGradient k‖) atTop (nhds 0)) :
    A.hasBoundedCorrectionTube := by
  obtain ⟨C, hc0, hC⟩ := hinv
  change 0 ≤ C at hc0
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  obtain ⟨S, hS⟩ := hs.bddAbove_range
  have hx (k) : ‖A.iterate k‖ ≤ R := by
    simpa [Metric.mem_closedBall] using hR ⟨k, rfl⟩
  have ht (k l) (hk : 1 ≤ k) (hn : A.active (k + 1)) :
      ‖A.trialNonbasic k l - (A.iterate k).2‖ ≤ |S| := by
    rw [A.trialNonbasic_sub_iterate_norm_eq_trialStepSize_mul hk hn]
    apply le_trans _ ((show A.initialStepSize k * ‖A.reducedGradient k‖ ≤ S
      from hS ⟨k, rfl⟩).trans (le_abs_self _))
    exact mul_le_mul_of_nonneg_right
      (div_le_self (A.initialStepSize_pos k hk hn).le (one_le_pow₀ (by norm_num))) (norm_nonneg _)
  have hslice (k l) (hk : 1 ≤ k) (hn : A.active (k + 1)) :
      ((A.iterate k).1, A.trialNonbasic k l) ∈
        Metric.closedBall (0 : Point) (R + |S|) := by
    have h := hx k
    rw [Prod.norm_def, max_le_iff] at h
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    refine ⟨h.1.trans (le_add_of_nonneg_right (abs_nonneg _)), ?_⟩
    exact (norm_le_norm_sub_add _ (A.iterate k).2).trans
      ((add_le_add (ht k l hk hn) h.2).trans_eq (add_comm _ _))
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Point) (R + |S|)).exists_bound_of_continuousOn
    hc.continuousOn
  let B := max (C * D) |S|
  refine ⟨Metric.closedBall 0 (R + B), isCompact_closedBall _ _, M, hm, ?_,
    fun k hk _ => hmul k hk⟩
  intro k l t hk hn hti
  have hd : ‖A.trialPoint k l 1 - A.iterate k‖ ≤ B := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(A.firstCorrectionBasicDisplacement_le_of_inverseBound
      (hC k hk (ha _ hk))).trans
        ((mul_le_mul_of_nonneg_left (hD _ (hslice k l hk hn)) hc0).trans (le_max_left _ _)),
      (ht k l hk hn).trans (le_max_right _ _)⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (norm_add_le _ _).trans
  apply add_le_add (hx k)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hti.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hti.2).trans hd

/-- With diminishing initial steps, eventually the first trial is accepted
after one correction. In particular the accepted decrease is at least half
the first-order prediction, without an extra large-step decrease rule. -/
theorem eventually_accepts_first_correction (A : Method)
    (hf : ContDiff ℝ 2 A.objective) (hc : ContDiff ℝ 2 A.constraint)
    (hm : A.feasibleSetEncodesConstraintZeroSet)
    (hi : A.toRun.uniformlyBoundedBasicJacobianInverse)
    (ht : A.hasBoundedCorrectionTube)
    (ha : ∀ k, 1 ≤ k → A.active k)
    (hα : Tendsto A.initialStepSize atTop (nhds 0))
    (hs : Tendsto (fun k => A.initialStepSize k * ‖A.reducedGradient k‖) atTop (nhds 0)) :
    ∃ D > 0, ∀ᶠ k in atTop, A.acceptedBacktrack k = 0 ∧
      A.iterate (k + 1) = A.trialPoint k 0 1 ∧
      ‖A.iterate (k + 1) - A.iterate k‖ ≤ D * (A.initialStepSize k * ‖A.reducedGradient k‖) ∧
      A.initialStepSize k * ‖A.reducedGradient k‖ ^ 2 ≤
        2 * (A.objective (A.iterate k) - A.objective (A.iterate (k + 1))) := by
  obtain ⟨he, D, hd, hdisp⟩ := A.firstCorrectionEstimates_of_boundedTube hf hc hm hi ht
  obtain ⟨K, hk0, η, hη, δ, hδ, hres, hobj, hu⟩ := A.uniformFirstCorrectionPackage he
  change 0 < K at hk0
  change 0 < η at hη
  change 0 < δ at hδ
  refine ⟨D, hd, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hs.eventually (gt_mem_nhds hη),
    hα.eventually (gt_mem_nhds hδ),
    hα.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * K)))] with k hk hr ho hαk
  have ha' := ha (k + 1) (by omega)
  have heq : generalizedReducedGradientTrialStepSize (A.initialStepSize k) 0 =
      A.initialStepSize k := by simp [generalizedReducedGradientTrialStepSize]
  have hr' := hres k 0 hk ha' (by rw [heq]; exact le_of_lt hr)
  have ho' := hobj k 0 hk ha' (by rw [heq]; exact le_of_lt ho)
  have hzero : A.acceptedBacktrack k = 0 := by
    by_contra h
    have hrj := A.acceptedCorrectionAt_eq_none_of_earlierBacktrackingRejected
      (A.earlierBacktrackingRejected k hk ha' 0 (Nat.pos_of_ne_zero h))
    rw [A.acceptedCorrectionAt_eq_some_one_of_step5_one_and_objectiveAccepts
      k 0 hr' ho'] at hrj
    contradiction
  have hn : A.iterate (k + 1) = A.trialPoint k 0 1 := by
    rw [A.iterate_succ_eq_acceptedTrialPoint_of_active hk ha']
    have hid := A.acceptedTrialPoint_eq_trialPoint_one_of_firstCorrectionAccepted hk ha'
      (by rw [hzero]; exact hr') (by rw [hzero]; exact ho')
    rwa [hzero] at hid
  refine ⟨hzero, hn, ?_, ?_⟩
  · rw [hn, ← heq]
    exact hdisp k 0 hk ha'
  · have hub := hu k 0 hk ha'
    rw [heq, ← hn] at hub
    have hstep : A.initialStepSize k < 1 / (2 * K) := hαk
    have hl := (lt_div_iff₀ (by positivity : 0 < 2 * K)).mp hstep
    have hp := A.initialStepSize_pos k hk ha'
    nlinarith only [hub, mul_le_mul_of_nonneg_right hl.le
      (mul_nonneg hp.le (sq_nonneg ‖A.reducedGradient k‖))]

/-- Theorem 11.3.3 for bounded trajectories. The first conclusion follows
directly, since the objective is bounded below on the compact closure of
the trajectory. The ratio in (11.3.6) tends to zero and its partial sums
in (11.3.7) diverge. -/
theorem tendsto_reducedGradientNorm_zero_of_bounded (A : Method)
    (hf : ContDiff ℝ 2 A.objective) (hc : ContDiff ℝ 2 A.constraint)
    (hm : A.feasibleSetEncodesConstraintZeroSet)
    (hi : A.toRun.uniformlyBoundedBasicJacobianInverse)
    (hb : Bornology.IsBounded (Set.range A.iterate))
    (h1136 : A.initialStepRatioTendsToZero)
    (h1137 : A.toRun.initialStepSizeOverReducedGradientNormPartialSumsDiverge)
    (ha : ∀ k, 1 ≤ k → A.active k) :
    Tendsto (fun k => ‖A.reducedGradient k‖) atTop (nhds 0) := by
  obtain ⟨M, hm0, G, _, L, hl, hmul, hg, hlip⟩ :=
    A.toRun.bounded_and_lipschitz_reducedGradient hf hc hb hi ha
  obtain ⟨hα, hs⟩ := A.initialStepLimits ha h1136 hg
  have ht := A.boundedTubeOfBoundedIterates hc.continuous hb hi ha hm0 hmul hs
  obtain ⟨D, hd, he⟩ := A.eventually_accepts_first_correction hf hc hm hi ht ha hα hs
  have hn : ¬ Tendsto (fun k => A.objective (A.iterate k)) atTop atBot := by
    obtain ⟨B, hB⟩ := (hb.isCompact_closure.image hf.continuous).bddBelow
    intro h
    obtain ⟨k, hk⟩ := (h.eventually (eventually_lt_atBot B)).exists
    exact hk.not_ge (hB ⟨_, subset_closure ⟨k, rfl⟩, rfl⟩)
  obtain ⟨f, hF, hlo⟩ := A.objectiveTailConverges_of_notAtBot ha hn
  apply (Filter.tendsto_add_atTop_iff_nat 1).mp
  refine LineSearch.tendsto_zero_of_normalized_step_sum
    (fun k => A.objective (A.iterate (k + 1))) (fun k => ‖A.reducedGradient (k + 1)‖)
    (fun k => A.initialStepSize (k + 1)) (mul_pos hl hd).le (fun _ => norm_nonneg _)
    hlo hF ?_ (A.tailInitialStepSizeOverReducedGradientNormPartialSumsDiverge h1137)
  filter_upwards [(tendsto_add_atTop_nat 1).eventually he] with k hk
  obtain ⟨_, _, hdisp, hdrop⟩ := hk
  refine ⟨(A.initialStepSize_pos _ (by omega) (ha _ (by omega))).le, hdrop, ?_⟩
  rw [mul_assoc]
  exact (norm_sub_norm_le _ _).trans ((hlip _ _ (by omega) (by omega)).trans
    (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact hdisp) hl.le))

/-- The objective alternative in the textbook, assuming boundedness of the
trajectory only in the case where the objective fails to escape below
every real number. -/
theorem tendsto_reducedGradientNorm_zero_or_objective_tendsto_atBot_of_step3 (A : Method)
    (hf : ContDiff ℝ 2 A.objective) (hc : ContDiff ℝ 2 A.constraint)
    (hm : A.feasibleSetEncodesConstraintZeroSet)
    (hi : A.toRun.uniformlyBoundedBasicJacobianInverse)
    (hb : ¬ Tendsto (fun k => A.objective (A.iterate k)) atTop atBot →
      Bornology.IsBounded (Set.range A.iterate))
    (h1136 : A.initialStepRatioTendsToZero)
    (h1137 : A.toRun.initialStepSizeOverReducedGradientNormPartialSumsDiverge)
    (ha : ∀ k, 1 ≤ k → A.active k) :
    Tendsto (fun k => ‖A.reducedGradient k‖) atTop (nhds 0) ∨
      Tendsto (fun k => A.objective (A.iterate k)) atTop atBot := by
  exact or_iff_not_imp_right.mpr fun hn =>
    A.tendsto_reducedGradientNorm_zero_of_bounded hf hc hm hi (hb hn) h1136 h1137 ha

end GeneralizedReducedGradientMethod
