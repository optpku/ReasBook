/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_4_5.Bounds

noncomputable section

open Filter Topology SunYuanProjection
open scoped Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace AdaptivePenaltyNullSpaceMethod

variable {ambientDim constraintDim tangentDim : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin ambientDim)
local notation "Method" => AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim


/-- Hypotheses common to the two assertions of Theorem 13.4.5.
The model is specified at each stage, and the exact stopping rule includes
the continuation of a finite run by a constant sequence. -/
structure ConvergenceData (method : Method) (f : Point → ℝ) (S : Set Point) : Prop where
  smooth : method.SmoothTrials f S
  stop : method.HasSourceFaithfulStoppingRun
  model : method.HasSourceQuadraticPenaltyModel f
  sigma : ∃ σ, ∀ᶠ k : ℕ in atTop, method.stageSigma (k + 1) = σ
  lower : ∃ p, ∀ k : ℕ, p ≤ method.merit (k + 1)
  pinv : Bornology.IsBounded (Set.range fun k : ℕ ↦ method.aPseudoInverse (k + 1))
  rho1 : 0 < method.ρ₁
  rho2 : 0 < method.ρ₂
  beta : method.β₀ < method.β₂

variable {f : EuclideanSpace ℝ (Fin ambientDim) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin ambientDim))}
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}

namespace ConvergenceData

theorem pinvBound (h : method.ConvergenceData f S) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P := by
  obtain ⟨A, ha⟩ := method.exists_pseudoinverseStageBound h.pinv
  exact ⟨max 1 A, le_max_left _ _, fun k hk => (ha k hk).trans (le_max_right _ _)⟩

theorem active (h : method.ConvergenceData f S) {k : ℕ}
    (hk : 1 ≤ k) (he : 0 < method.stoppingResidual k) : ¬method.terminatedAt k :=
  fun ht => he.ne' ((h.stop.1 k hk).mp ht)

theorem accepted (h : method.ConvergenceData f S) {k : ℕ}
    (hk : 1 ≤ k) (hn : ¬method.terminatedAt k)
    (hs : method.stageSigma (k + 1) = method.stageSigma k) (ha : method.β₀ < method.ratio k)
    (hp : 0 < method.predictedReduction k) :
    method.merit k - method.merit (k + 1) = method.ratio k * method.predictedReduction k := by
  rw [merit_drop h.model hk hn hs, if_pos ha, method.ratio_eq_at hk hn, div_mul_cancel₀ _ hp.ne']

theorem nonincrease (h : method.ConvergenceData f S) {k : ℕ}
    (hk : 1 ≤ k) (hs : method.stageSigma (k + 1) = method.stageSigma k) :
    method.merit (k + 1) ≤ method.merit k := by
  by_cases hn : method.terminatedAt k
  · have he := (h.stop.2 hk (Nat.le_succ k) hn).2.2.1
    rw [merit, merit, h.model.penalty _ (by omega), h.model.penalty _ hk, hs, he]
  by_cases ha : method.β₀ < method.ratio k
  · obtain ⟨P, hP, hi⟩ := h.pinvBound
    have hp := predicted_pos hP hi h.rho1 h.rho2 hk hn
    exact sub_nonneg.mp ((h.accepted hk hn hs ha hp).symm ▸
      mul_nonneg (method.beta0_nonneg.trans ha.le) hp.le :
        0 ≤ method.merit k - method.merit (k + 1))
  · apply sub_nonneg.mp
    rw [merit_drop h.model hk hn hs, if_neg ha]

theorem merit_limit (h : method.ConvergenceData f S) :
    ∃ p, Tendsto (fun k : ℕ => method.merit (k + 1)) atTop (𝓝 p) := by
  obtain ⟨σ, hσ⟩ := h.sigma
  obtain ⟨N, hN⟩ := eventually_atTop.1 hσ
  obtain ⟨p, hp⟩ := h.lower
  let v (k : ℕ) := method.merit (k + N + 1)
  have ha : Antitone v := by
    apply antitone_nat_of_succ_le
    intro k
    dsimp [v]
    rw [show k + 1 + N = k + N + 1 by omega]
    exact h.nonincrease (by omega) ((hN _ (by omega)).trans (hN _ (by omega)).symm)
  have hb : BddBelow (Set.range v) := by
    refine ⟨p, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hp (k + N)
  exact ⟨iInf v, (tendsto_add_atTop_iff_nat N).1 (tendsto_atTop_ciInf ha hb)⟩

/-- The source divergence condition rules out a positive lower bound for the
stopping residual. Rejected steps are covered by the radius update. -/
theorem no_lower (h : method.ConvergenceData f S)
    (hs : ¬Summable (fun k : ℕ => 1 / method.hessianNormEnvelope (k + 1))) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in atTop, δ ≤ method.stoppingResidual (k + 1) := by
  obtain ⟨P, hP, hi⟩ := h.pinvBound
  obtain ⟨p, hp⟩ := h.lower
  obtain ⟨K, hg⟩ := h.smooth.regular
  obtain ⟨σ, hσ⟩ := h.sigma
  have hM : ∀ k : ℕ, 0 < method.hessianNormEnvelope k :=
    fun k => zero_lt_one.trans_le (method.one_le_hessianNormEnvelope k)
  refine TrustRegion.no_positive_tail (R := fun k => method.radius (k + 1))
    (method.beta3_pos.trans method.beta3_lt_beta4) method.beta4_lt_one
    (method.beta4_lt_one.trans method.one_lt_beta1).le (fun k => hM _)
    (fun i j hij => method.hessianNormEnvelope_monotone (Nat.add_le_add_right hij 1))
    (fun k => method.radius_pos _ (by omega)) hp hs ?_
  intro δ hδ
  obtain ⟨c, hc, hpred⟩ := predicted_bound hP hi h.rho1 h.rho2 hδ
  let C := 1 + K + |σ| * (constraintDim : ℝ) * K
  have hC : 0 < C := by
    have := hg.nonneg
    unfold C
    positivity
  have ht := lt_min zero_lt_one (div_pos (mul_pos (sub_pos.mpr method.beta2_lt_one) hc) hC)
  refine ⟨method.β₃ * min 1 ((1 - method.β₂) * c / C), method.β₂ * c,
    mul_pos method.beta3_pos ht, mul_pos method.beta2_pos hc, ?_⟩
  filter_upwards [hσ, (tendsto_add_atTop_nat 1).eventually hσ] with k hkσ hkσ'
  have hk : 1 ≤ k + 1 := by omega
  have heq : method.stageSigma (k + 1 + 1) = method.stageSigma (k + 1) := hkσ'.trans hkσ.symm
  intro he
  have hn := h.active hk (hδ.trans_le he)
  have hu := method.radius_succ_spec_of_not_terminated _ hk hn
  have hp0 := predicted_pos hP hi h.rho1 h.rho2 hk hn
  have hlo := hpred _ hk hn he
  unfold nullSpaceRadiusUpdateCondition at hu
  by_cases hr : method.ratio (k + 1) < method.β₂
  · rw [if_pos hr] at hu
    have hv := reduction_error h.smooth h.model hg hk hn
    rw [hkσ] at hv
    have hd := TrustRegion.low_ratio_step (hM _) (norm_nonneg _) (method.trial_bound _ hk hn)
      hc hC method.beta2_lt_one hlo hp0 hv (by rwa [← method.ratio_eq_at hk hn])
    left
    refine ⟨?_, hu.2.le, h.nonincrease hk heq⟩
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left hd method.beta3_pos.le).trans hu.1.le
  · rw [if_neg hr] at hu
    have ha := h.beta.trans_le (not_lt.mp hr)
    right
    refine ⟨hu.1.le, hu.2.le, ?_⟩
    rw [h.accepted hk hn heq ha hp0, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlo method.beta2_pos.le).trans
      (mul_le_mul_of_nonneg_right (not_lt.mp hr) hp0.le)

theorem convergence (h : method.ConvergenceData f S)
    (hb : Bornology.IsBounded (Set.range fun k : ℕ ↦ method.hessianApproximation (k + 1)))
    (hb0 : 0 < method.β₀) :
    Tendsto (fun k : ℕ => method.stoppingResidual (k + 1)) atTop (𝓝 0) := by
  obtain ⟨B, hB, hbounded⟩ := method.exists_hessianNormEnvelopeStageBound hb
  have hM : ∀ k : ℕ, 0 < method.hessianNormEnvelope (k + 1) ∧
      method.hessianNormEnvelope (k + 1) ≤ B :=
    fun k => ⟨zero_lt_one.trans_le (method.one_le_hessianNormEnvelope _), hbounded _ (by omega)⟩
  have hs : ¬Summable (fun k : ℕ => 1 / method.hessianNormEnvelope (k + 1)) := by
    intro hu
    exact (not_le_of_gt (one_div_pos.mpr hB)) (ge_of_tendsto hu.tendsto_atTop_zero
      (Eventually.of_forall fun k => one_div_le_one_div_of_le (hM k).1 (hM k).2))
  obtain ⟨p, hp⟩ := h.merit_limit
  have hd := hp.sub (hp.comp (tendsto_add_atTop_nat 1))
  rw [sub_self] at hd
  refine TrustRegion.tendsto_zero_of_merit (fun _ => method.stoppingResidual_nonneg _)
    (h.no_lower hs) hp ?_
  obtain ⟨P, hP, hi⟩ := h.pinvBound
  obtain ⟨K, hg⟩ := h.smooth.regular
  obtain ⟨σ, hσ⟩ := h.sigma
  let L := 2 * K + K * (P * K)
  have hl : 0 ≤ L := by
    have := hg.nonneg
    have := zero_le_one.trans hP
    unfold L
    positivity
  intro δ hδ
  obtain ⟨c, hc, hpred⟩ := predicted_bound hP hi h.rho1 h.rho2 hδ
  refine ⟨L / (method.β₀ * c), div_nonneg hl (mul_pos hb0 hc).le,
    TrustRegion.descent_control (a := fun k => method.radius (k + 1))
      (mul_pos hb0 hc) hl hB hM hd ?_⟩
  filter_upwards [hσ, (tendsto_add_atTop_nat 1).eventually hσ] with k hkσ hkσ'
  have hk : 1 ≤ k + 1 := by omega
  have heq : method.stageSigma (k + 1 + 1) = method.stageSigma (k + 1) := hkσ'.trans hkσ.symm
  intro he
  have hn := h.active hk (hδ.trans_le he)
  have hm := residual_motion h.smooth hP hi hg hk hn
  rw [method.iterate_succ_of_not_terminated _ hk hn, nullSpaceAcceptedPoint] at hm
  by_cases ha : method.β₀ < method.ratio (k + 1)
  · rw [if_pos ha, add_sub_cancel_left] at hm
    have hp0 := predicted_pos hP hi h.rho1 h.rho2 hk hn
    right
    refine ⟨hm.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (method.trial_bound _ hk hn) hl)), ?_⟩
    rw [h.accepted hk hn heq ha hp0, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hpred _ hk hn he) hb0.le).trans
      (mul_le_mul_of_nonneg_right ha.le hp0.le)
  · rw [if_neg ha, sub_self, norm_zero, mul_zero, add_zero] at hm
    exact Or.inl ⟨hm, h.nonincrease hk heq⟩

end ConvergenceData

end AdaptivePenaltyNullSpaceMethod
