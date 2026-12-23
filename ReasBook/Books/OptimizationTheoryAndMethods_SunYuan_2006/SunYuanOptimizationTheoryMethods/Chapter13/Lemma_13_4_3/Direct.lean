/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Bounds
import ReasLib.Optimization.TrustRegion.StepLowerBound

/-!
# Step lengths in the adaptive null-space method

Sun and Yuan, Lemma 13.4.3, pp. 576–578. The residual lower bound and
smooth model data imply (13.4.40) directly. A low ratio bounds the step
from below through the model error, and a high ratio preserves the radius.
An upper estimate on the predicted decrease then bounds every trial step.
This argument works for every prefix, including all stages before a stop.
-/

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace AdaptivePenaltyNullSpaceMethod

variable {ambientDim constraintDim tangentDim : ℕ}
    {f : EuclideanSpace ℝ (Fin ambientDim) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin ambientDim))}
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}

/-- The same constants work for every executed stage with residual bounded
away from zero throughout the prefix. Neither the step alternative (13.4.46)
nor a radius bound is an assumption. The penalty need only be bounded,
so it may change at every stage. -/
theorem exists_trialStepNormLowerBound (h : method.SmoothTrials f S)
    (hm : method.HasSourceQuadraticPenaltyModel f)
    {P T : ℝ} (hP : 1 ≤ P) (hi : ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P)
    (hT : 0 ≤ T) (hσ : ∀ k, 1 ≤ k → ¬method.terminatedAt k → |method.stageSigma k| ≤ T)
    (ha : 0 < method.ρ₁) (hb : 0 < method.ρ₂) {δ : ℝ} (hδ : 0 < δ) :
    ∃ β₅ : ℝ, 0 < β₅ ∧ ∀ k, 1 ≤ k →
      (∀ i, 1 ≤ i → i ≤ k → ¬method.terminatedAt i ∧ δ ≤ method.stoppingResidual i) →
      β₅ / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖ := by
  obtain ⟨K, hg⟩ := h.regular
  obtain ⟨c, hc, hpred⟩ := predicted_bound hP hi ha hb hδ
  let C := 1 + K + T * (constraintDim : ℝ) * K
  have hK := hg.nonneg
  have hC : 0 < C := by unfold C; positivity
  have hCt (k : ℕ) (hk : 1 ≤ k) (hn : ¬method.terminatedAt k) :
      1 + K + |method.stageSigma k| * (constraintDim : ℝ) * K ≤ C := by
    unfold C
    gcongr
    exact hσ _ hk hn
  have hM (k) : 0 < method.hessianNormEnvelope k :=
    zero_lt_one.trans_le (method.one_le_hessianNormEnvelope _)
  let a := method.β₃ * min 1 ((1 - method.β₂) * c / C)
  let τ := min a (min 1 (method.radius 1))
  have ht : 0 < τ :=
    lt_min (mul_pos method.beta3_pos (lt_min zero_lt_one
      (div_pos (mul_pos (sub_pos.mpr method.beta2_lt_one) hc) hC)))
        (lt_min zero_lt_one (method.radius_pos _ le_rfl))
  have ht1 : τ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hrad : ∀ k, 1 ≤ k →
      (∀ i, 1 ≤ i → i < k → ¬method.terminatedAt i ∧ δ ≤ method.stoppingResidual i) →
      τ / method.hessianNormEnvelope k ≤ method.radius k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      exact fun _ => (div_le_self ht.le (method.one_le_hessianNormEnvelope _)).trans
        ((min_le_right _ _).trans (min_le_right _ _))
    | succ k hk ih =>
      intro hp
      obtain ⟨hn, he⟩ := hp k hk (Nat.lt_succ_self _)
      have hprev := ih fun i hi hi' => hp i hi (Nat.lt_succ_of_lt hi')
      have hu := method.radius_succ_spec_of_not_terminated _ hk hn
      unfold nullSpaceRadiusUpdateCondition at hu
      have hv := (reduction_error h hm hg hk hn).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hCt k hk hn)
          (hM k).le) (sq_nonneg _))
      apply TrustRegion.normalized_radius_next (hM k)
        (method.hessianNormEnvelope_monotone (Nat.le_succ _)) (norm_nonneg _)
        (method.trial_bound _ hk hn) hc hC method.beta2_lt_one method.beta3_pos
        (hpred _ hk hn he) (predicted_pos hP hi ha hb hk hn) hv _ ht (min_le_left _ _) hprev
      rw [← method.ratio_eq_at hk hn]
      split at hu
      · rename_i hr
        rw [if_pos hr]
        exact hu.1.le
      · rename_i hr
        rw [if_neg hr]
        exact hu.1.le
  refine ⟨min 1 (c * τ / C), lt_min zero_lt_one (div_pos (mul_pos hc ht) hC), ?_⟩
  intro k hk hp
  obtain ⟨hn, he⟩ := hp k hk le_rfl
  apply TrustRegion.step_lower_bound (hM k) hc hC ht1
    (hrad _ hk (fun i hi hi' => hp i hi hi'.le)) (hpred _ hk hn he)
  intro hd
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hCt k hk hn) (norm_nonneg _))
  have hnorm : ∀ u v : EuclideanSpace ℝ (Fin constraintDim),
      |constraintOneNorm u - constraintOneNorm v| ≤ (constraintDim : ℝ) * ‖u - v‖ := by
    intro u v
    simpa only [Fintype.card_fin, constraintOneNorm] using TrustRegion.oneNorm_change u v
  have hB : ‖(method.hessianApproximation k).toEuclideanLin.toContinuousLinearMap‖ ≤
      method.hessianNormEnvelope k :=
    (le_add_of_nonneg_left zero_le_one).trans
      (method.one_add_hessianApproximationNorm_le_hessianNormEnvelope hk)
  apply TrustRegion.predicted_le_of_small_step (c := method.constraintResidualAt (method.iterate k))
    (Nat.cast_nonneg constraintDim) hnorm (hg.gradBound _ (h.iterates k hk))
    (hg.jacBound _ (h.iterates k hk)) hB hd
  rw [method.predictedReduction_spec_at hk hn, hm.model k hk]
  simp only [nullSpacePredictedReduction, sourceQuadraticPenaltyModel, map_zero,
    inner_zero_right, add_zero, sub_self, LinearMap.coe_toContinuousLinearMap']
  ring

/-- Version quantified over all live stages. The prefix property merely
rules out recording another step after a stop. -/
theorem trialStepNormLowerBound_of_bounded_model
    (h : method.SmoothTrials f S)
    (hm : method.HasSourceQuadraticPenaltyModel f)
    {P T : ℝ} (hP : 1 ≤ P) (hi : ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P)
    (hT : 0 ≤ T) (hσ : ∀ k, 1 ≤ k → ¬method.terminatedAt k → |method.stageSigma k| ≤ T)
    (ha : 0 < method.ρ₁) (hb : 0 < method.ρ₂)
    (hstop : ∀ i k, 1 ≤ i → i ≤ k → method.terminatedAt i → method.terminatedAt k)
    {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k, 1 ≤ k → ¬method.terminatedAt k → δ ≤ method.stoppingResidual k) :
    ∃ β₅ : ℝ, 0 < β₅ ∧ ∀ k, 1 ≤ k → ¬method.terminatedAt k →
      β₅ / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖ := by
  obtain ⟨b, hb', hstep⟩ := exists_trialStepNormLowerBound h hm hP hi hT hσ ha hb hδ
  refine ⟨b, hb', fun k hk hn => hstep k hk ?_⟩
  intro i hi hik
  have hn' : ¬method.terminatedAt i := mt (hstop i k hi hik) hn
  exact ⟨hn', hr i hi hn'⟩

end AdaptivePenaltyNullSpaceMethod
