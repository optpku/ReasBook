/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_4_3.Direct

/-! # The auxiliary estimates for Theorem 13.4.5

The step bound of Lemma 13.4.3 needs a uniform residual lower bound over
the live prefix. With that quantifier it yields both the step and prediction
bounds directly and excludes any subsequence with a vanishing normalized
radius. For the sampled model estimates it suffices that the radii tend to
zero along the sampled indices. No condition on rejected trials is needed.
-/

noncomputable section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace AdaptivePenaltyNullSpaceMethod
namespace ConvergenceData

variable {ambientDim constraintDim tangentDim : ℕ}
    {f : EuclideanSpace ℝ (Fin ambientDim) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin ambientDim))}
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}

lemma sigma_bound (h : method.ConvergenceData f S) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ k, 1 ≤ k → |method.stageSigma k| ≤ T := by
  obtain ⟨σ, hs⟩ := h.sigma
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  let t := ∑ j ∈ Finset.range (N+1), |method.stageSigma j|
  have ht : 0 ≤ t := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max |σ| t, ht.trans (le_max_right _ _), ?_⟩
  intro k hk
  by_cases hn : N < k
  · have he := hN (k-1) (by omega)
    rw [Nat.sub_add_cancel hk] at he
    rw [he]
    exact le_max_left _ _
  · refine le_trans ?_ (le_max_right _ _)
    exact Finset.single_le_sum (f := fun j => |method.stageSigma j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))

/-- The direct step bound is the conclusion for which the older argument
tried to first establish a two-branch step alternative. -/
theorem acceptedCoreData_ofTheorem1345Hypotheses
    (h : method.ConvergenceData f S) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k, 1 ≤ k → ¬method.terminatedAt k → δ ≤ method.stoppingResidual k) :
    (∃ b : ℝ, 0 < b ∧ ∀ k, 1 ≤ k → ¬method.terminatedAt k →
      b / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖) ∧
    (∃ Cpred : ℝ, 0 < Cpred ∧ ∀ k, 1 ≤ k → ¬method.terminatedAt k →
      δ ≤ method.stoppingResidual k →
        Cpred / method.hessianNormEnvelope k ≤ method.predictedReduction k) := by
  obtain ⟨P, hP, hi⟩ := h.pinvBound
  obtain ⟨T, hT, hσ⟩ := h.sigma_bound
  obtain ⟨b, hb, hstep⟩ := trialStepNormLowerBound_of_bounded_model h.smooth h.model
    hP hi hT (fun k hk _ => hσ k hk) h.rho1 h.rho2
    (fun _ _ hk hl ht => (h.stop.2 hk hl ht).1) hδ hr
  obtain ⟨c, hc, hp⟩ := predicted_bound hP hi h.rho1 h.rho2 hδ
  refine ⟨⟨b, hb, hstep⟩, c * min b 1, mul_pos hc (lt_min hb zero_lt_one), ?_⟩
  intro k hk hn he
  have hm := zero_le_one.trans (method.one_le_hessianNormEnvelope k)
  rw [mul_div_assoc]
  apply le_trans _ (hp k hk hn he)
  apply mul_le_mul_of_nonneg_left _ hc.le
  exact le_min
    ((div_le_div_of_nonneg_right (min_le_left _ _) hm).trans
      ((hstep k hk hn).trans (method.trial_bound k hk hn)))
    (div_le_div_of_nonneg_right (min_le_right _ _) hm)

/-- All active stages have a positive normalized radius. In particular
the forbidden subsequence on the large-step branch cannot exist. -/
theorem largeStepBranchRadiusEnvelopeContradictionOwner_ofTheorem1345Hypotheses
    (h : method.ConvergenceData f S) {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k, 1 ≤ k → ¬method.terminatedAt k → δ ≤ method.stoppingResidual k) :
    method.largeStepBranchRadiusEnvelopeContradiction := by
  obtain ⟨b, hb, hstep⟩ := (h.acceptedCoreData_ofTheorem1345Hypotheses hδ hr).1
  rintro _ _ ⟨φ, _, hφ, ha, _, ht⟩
  apply hb.not_ge
  refine ge_of_tendsto ht (Eventually.of_forall fun j => ?_)
  exact (div_le_iff₀ (zero_lt_one.trans_le (method.one_le_hessianNormEnvelope _))).mp
    ((hstep _ (hφ j) (ha j)).trans (method.trial_bound _ (hφ j) (ha j)))

/-- The two original quantitative conclusions for a shrinking sampled
sequence. In particular no estimate for the full trajectory is assumed. -/
theorem sampledPredictedLowerAndError_ofTheorem1345Hypotheses
    (h : method.ConvergenceData f S)
    (hb : Bornology.IsBounded (Set.range fun k : ℕ ↦ method.hessianApproximation (k + 1)))
    {δ : ℝ} (hδ : 0 < δ) {φ : ℕ → ℕ}
    (hr : ∀ n, δ ≤ method.stoppingResidual (φ n + 1))
    (ht : Tendsto (fun n => method.radius (φ n + 1)) atTop (𝓝 0)) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᶠ n : ℕ in atTop,
        c * method.radius (φ n + 1) ≤ method.predictedReduction (φ n + 1)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        |method.actualReduction (φ n + 1) - method.predictedReduction (φ n + 1)| ≤
          ε * method.radius (φ n + 1)) := by
  obtain ⟨P, hP, hi⟩ := h.pinvBound
  obtain ⟨c, hc, hp⟩ := predicted_bound hP hi h.rho1 h.rho2 hδ
  obtain ⟨B, hB, hM⟩ := method.exists_hessianNormEnvelopeStageBound hb
  obtain ⟨T, hT, hs⟩ := h.sigma_bound
  obtain ⟨K, hg⟩ := h.smooth.regular
  let C := 1 + K + T * (constraintDim : ℝ) * K
  have hK := hg.nonneg
  have hC : 0 < C := by unfold C; positivity
  have hk (n : ℕ) : 1 ≤ φ n + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hn (n : ℕ) := h.active (hk n) (hδ.trans_le (hr n))
  refine ⟨c, hc, ?_, ?_⟩
  · filter_upwards [ht.eventually (gt_mem_nhds (one_div_pos.mpr hB))] with n hl
    have he := hl.le.trans (one_div_le_one_div_of_le
      (zero_lt_one.trans_le (method.one_le_hessianNormEnvelope _)) (hM _ (hk n)))
    simpa only [min_eq_left he] using hp _ (hk n) (hn n) (hr n)
  · intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds (div_pos hε (mul_pos hC hB)))] with n hl
    have hσ : 1 + K + |method.stageSigma (φ n + 1)| * (constraintDim : ℝ) * K ≤ C := by
      unfold C
      gcongr
      exact hs _ (hk n)
    have hm := zero_le_one.trans (method.one_le_hessianNormEnvelope (φ n + 1))
    have hd := method.trial_bound _ (hk n) (hn n)
    refine le_trans (reduction_error h.smooth h.model hg (hk n) (hn n)) ?_
    calc
      _ ≤ C * B * method.radius (φ n + 1) ^ 2 := by
        exact mul_le_mul (mul_le_mul hσ (hM _ (hk n)) hm hC.le)
          (pow_le_pow_left₀ (norm_nonneg _) hd _) (sq_nonneg _) (mul_pos hC hB).le
      _ ≤ ε * method.radius (φ n + 1) := by
        rw [sq, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (method.radius_pos _ (hk n)).le
        rw [mul_comm]
        exact (le_div_iff₀ (mul_pos hC hB)).mp hl.le

/-- Consequently the sampled ratios eventually clear the acceptance
threshold. This uses just the estimates above and the ratio definition. -/
theorem accepted_on_shrinking_sample
    (h : method.ConvergenceData f S)
    (hb : Bornology.IsBounded (Set.range fun k : ℕ ↦ method.hessianApproximation (k + 1)))
    {δ : ℝ} (hδ : 0 < δ) {φ : ℕ → ℕ}
    (hr : ∀ n, δ ≤ method.stoppingResidual (φ n + 1))
    (ht : Tendsto (fun n => method.radius (φ n + 1)) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, method.β₀ < method.ratio (φ n + 1) := by
  obtain ⟨c, hc, hp, he⟩ := h.sampledPredictedLowerAndError_ofTheorem1345Hypotheses hb hδ hr ht
  have hβ := sub_pos.mpr method.beta2_lt_one
  filter_upwards [hp, he _ (mul_pos hβ hc)] with n hl hu
  have hk : 1 ≤ φ n + 1 := by omega
  have hn := h.active hk (hδ.trans_le (hr n))
  have hpos := (mul_pos hc (method.radius_pos _ hk)).trans_le hl
  rw [method.ratio_eq_at hk hn]
  apply h.beta.trans_le
  rw [le_div_iff₀ hpos]
  linarith only [(abs_le.mp hu).1, mul_le_mul_of_nonneg_left hl hβ.le]

end ConvergenceData
end AdaptivePenaltyNullSpaceMethod
