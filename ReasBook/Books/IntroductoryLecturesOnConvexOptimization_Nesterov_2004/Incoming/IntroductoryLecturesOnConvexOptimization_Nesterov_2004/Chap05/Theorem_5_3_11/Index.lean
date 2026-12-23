/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_3_11.Basic

open scoped Gradient NewtonDecrement

noncomputable section

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The stopping-index half of the Chapter 5 path-following stopping theorem, extracted as a named
companion lemma for the explicit Chapter 5 logarithmic stopping-index estimate under the
short-step growth hypotheses. -/
theorem pathFollowing_stopIndex_le_natCeil_terminationBound
    {dom : Set E} {ν : NNReal} {F : E → ℝ}
    [IsSelfConcordantBarrierOnWith dom ν F]
    (c : E)
    (xStar : dom)
    (hxStarH : (fderiv ℝ (∇ F) (xStar : E)).det ≠ 0)
    {β γ ε : ℝ}
    (t : ℕ → ℝ)
    (stopIndex : ℕ)
    (epsilon_pos : 0 < ε)
    (beta_nonneg : 0 ≤ β)
    (beta_lt_half : β < 1 / 2)
    (hγ_pos : 0 < γ)
    (referenceObjectiveNorm_pos :
      0 <
        HessianDualLocalNorm.ofDetNeZero F (xStar : E)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2)
          hxStarH
          ((InnerProductSpace.toDual ℝ E) c))
    (hcontinue :
      ∀ ⦃k : ℕ⦄, k < stopIndex → t k < barrierPathFollowingStoppingThreshold ν β ε)
    (hstop : barrierPathFollowingStoppingThreshold ν β ε ≤ t stopIndex)
    (hgrowth :
      ∀ k : ℕ, 1 ≤ k →
        (γ * (1 - 2 * β)) /
            ((1 - β) *
                HessianDualLocalNorm.ofDetNeZero F (xStar : E)
                  (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2)
                  hxStarH
                  ((InnerProductSpace.toDual ℝ E) c)) *
            (1 + γ / (β + Real.sqrt (ν : ℝ))) ^ (k - 1) ≤
          t k) :
    stopIndex ≤
      ⌈barrierPathFollowingTerminationBound ν β γ ε
        (HessianDualLocalNorm.ofDetNeZero F (xStar : E)
          (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2) hxStarH
          ((InnerProductSpace.toDual ℝ E) c))⌉₊ :=
  by
  let referenceObjectiveNorm :=
    HessianDualLocalNorm.ofDetNeZero F (xStar : E)
      (IsSelfConcordantOnWith.hessian_isPositive_of_mem 1 xStar.2) hxStarH
      ((InnerProductSpace.toDual ℝ E) c)
  let threshold := barrierPathFollowingStoppingThreshold ν β ε
  let growthBase := 1 + γ / (β + Real.sqrt (ν : ℝ))
  let growthHead := (γ * (1 - 2 * β)) / ((1 - β) * referenceObjectiveNorm)
  let logRatio := (threshold * (1 - β) * referenceObjectiveNorm) / (γ * (1 - 2 * β))
  have hbeta_lt_one : β < 1 := by
    linarith
  have hOne_le_bound :
      (1 : ℝ) ≤ barrierPathFollowingTerminationBound ν β γ ε referenceObjectiveNorm := by
    rw [barrierPathFollowingTerminationBound_def]
    exact le_max_left _ _
  have hbound_pos : 0 < barrierPathFollowingTerminationBound ν β γ ε referenceObjectiveNorm := by
    linarith
  by_cases hstop_zero : stopIndex = 0
  · simpa [hstop_zero]
  by_cases hstop_one : stopIndex = 1
  · -- If the method stops at the first positive index, the clipped bound is automatic.
    simpa [hstop_one] using (Nat.one_le_ceil_iff.2 hbound_pos)
  have hstop_gt_one : 1 < stopIndex := by
    omega
  let k : ℕ := stopIndex - 1
  have hk_pos : 1 ≤ k := by
    dsimp [k]
    omega
  have hk_lt : k < stopIndex := by
    dsimp [k]
    omega
  have hsuc : k + 1 = stopIndex := by
    dsimp [k]
    omega
  have hcontinuek : t k < threshold := by
    simpa [threshold] using hcontinue hk_lt
  have hgrowthk : growthHead * growthBase ^ (k - 1) ≤ t k := by
    simpa [growthHead, growthBase, referenceObjectiveNorm] using hgrowth k hk_pos
  have hcore :
      growthHead * growthBase ^ (k - 1) < threshold := by
    exact lt_of_le_of_lt hgrowthk hcontinuek
  have hone_sub_beta_pos : 0 < 1 - β := by
    linarith
  have hone_sub_two_beta_pos : 0 < 1 - 2 * β := by
    linarith
  have hgrowthHead_pos : 0 < growthHead := by
    dsimp [growthHead]
    exact div_pos (mul_pos hγ_pos hone_sub_two_beta_pos)
      (mul_pos hone_sub_beta_pos referenceObjectiveNorm_pos)
  have hthreshold_pos : 0 < threshold := by
    exact lt_of_lt_of_le (by
      have hpow_pos : 0 < growthBase ^ (k - 1) := by positivity
      exact mul_pos hgrowthHead_pos hpow_pos) hcore.le
  have hnumerator_pos :
      0 < (ν : ℝ) + ((β + Real.sqrt (ν : ℝ)) * β) / (1 - β) := by
    unfold threshold at hthreshold_pos
    rw [barrierPathFollowingStoppingThreshold_def] at hthreshold_pos
    simpa using (lt_div_iff₀ epsilon_pos).mp hthreshold_pos
  have hdenom_pos : 0 < β + Real.sqrt (ν : ℝ) := by
    by_contra hdenom_pos
    have hdenom_nonpos : β + Real.sqrt (ν : ℝ) ≤ 0 := le_of_not_gt hdenom_pos
    have hdenom_nonneg : 0 ≤ β + Real.sqrt (ν : ℝ) := by positivity
    have hdenom_zero : β + Real.sqrt (ν : ℝ) = 0 := le_antisymm hdenom_nonpos hdenom_nonneg
    have hsqrt_zero : Real.sqrt (ν : ℝ) = 0 := by
      nlinarith [beta_nonneg, Real.sqrt_nonneg (ν : ℝ), hdenom_zero]
    have hnu_zero : (ν : ℝ) = 0 := by
      have hnu_nonneg : 0 ≤ (ν : ℝ) := by exact_mod_cast ν.2
      nlinarith [Real.sq_sqrt hnu_nonneg, hsqrt_zero]
    have hbeta_zero : β = 0 := by
      nlinarith [hdenom_zero, hsqrt_zero]
    rw [hsqrt_zero, hnu_zero, hbeta_zero] at hnumerator_pos
    norm_num at hnumerator_pos
  have hgrowthBase_gt_one : 1 < growthBase := by
    dsimp [growthBase]
    have hfrac_pos : 0 < γ / (β + Real.sqrt (ν : ℝ)) := by
      exact div_pos hγ_pos hdenom_pos
    linarith
  have hgrowthBase_pos : 0 < growthBase := by
    linarith
  have hlogBase_pos : 0 < Real.log growthBase := by
    exact Real.log_pos hgrowthBase_gt_one
  have hlogRatio_eq : threshold / growthHead = logRatio := by
    dsimp [growthHead, logRatio]
    field_simp [referenceObjectiveNorm_pos.ne', hγ_pos.ne', hone_sub_beta_pos.ne',
      hbeta_lt_one.ne, hbeta_lt_one.ne', hone_sub_two_beta_pos.ne']
  have hpow_lt :
      growthBase ^ (k - 1) < logRatio := by
    have hdiv_lt : growthBase ^ (k - 1) < threshold / growthHead := by
      exact (lt_div_iff₀ hgrowthHead_pos).2 (by rw [mul_comm]; exact hcore)
    simpa [hlogRatio_eq] using hdiv_lt
  have hlogRatio_pos : 0 < logRatio := by
    exact lt_of_lt_of_le (by
      have hpow_pos : 0 < growthBase ^ (k - 1) := by positivity
      exact hpow_pos) hpow_lt.le
  have hlog_lt :
      Real.log (growthBase ^ (k - 1 : ℕ)) < Real.log logRatio := by
    exact Real.log_lt_log (by positivity) hpow_lt
  have hk_sub :
      ((k - 1 : ℕ) : ℝ) * Real.log growthBase < Real.log logRatio := by
    simpa [Real.rpow_natCast, Real.log_rpow hgrowthBase_pos] using hlog_lt
  have hk_sub_div :
      ((k - 1 : ℕ) : ℝ) < Real.log logRatio / Real.log growthBase := by
    exact (lt_div_iff₀ hlogBase_pos).2 hk_sub
  have hk_pred : (k - 1) + 1 = k := by
    omega
  have hkReal :
      (k : ℝ) <
        1 + Real.log logRatio / Real.log growthBase := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      exact_mod_cast hk_pred
    linarith
  have hceil :
      k + 1 ≤
        ⌈1 + Real.log logRatio / Real.log growthBase⌉₊ := by
    exact Nat.add_one_le_ceil_iff.2 hkReal
  have hbound_mono :
      1 + Real.log logRatio / Real.log growthBase ≤
        barrierPathFollowingTerminationBound ν β γ ε referenceObjectiveNorm := by
    rw [barrierPathFollowingTerminationBound_def]
    exact le_max_right _ _
  have hceil_bound :
      stopIndex ≤
        ⌈barrierPathFollowingTerminationBound ν β γ ε referenceObjectiveNorm⌉₊ := by
    refine le_trans ?_ (Nat.ceil_mono hbound_mono)
    simpa [hsuc, logRatio, growthBase, threshold, referenceObjectiveNorm] using hceil
  simpa [referenceObjectiveNorm] using hceil_bound


end
