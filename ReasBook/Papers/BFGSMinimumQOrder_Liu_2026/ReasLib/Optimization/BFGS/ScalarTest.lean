/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yin Liu
-/

import ReasLib.Analysis.Convergence.LogModulus

open Filter Topology Asymptotics
namespace BFGS

variable {E G δ : ℕ → ℝ}

/-- Index k represents the ratio from k+1 to k+2. G is the gradient norm. -/
structure ScalarData (E G δ : ℕ → ℝ) : Prop where
  pos : ∀ k, 0 < G k
  recurrence : ∀ k, G (k + 2) / G (k + 1) =
    |δ (k + 1) - δ k| / Real.sqrt (1 + δ k ^ 2)
  small : Tendsto δ atTop (𝓝 0)
  comparable : ∀ᶠ k in atTop, G k / 2 ≤ E k ∧ E k ≤ 2 * G k

namespace ScalarData
variable (h : ScalarData E G δ)
include h

theorem positive : ∀ᶠ k in atTop, 0 < E k := by
  filter_upwards [h.comparable] with k hk
  linarith [h.pos k]

theorem bounds : ∀ᶠ k in atTop,
    |δ (k + 1) - δ k| / 8 ≤ E (k + 2) / E (k + 1) ∧
    E (k + 2) / E (k + 1) ≤ 4 * |δ (k + 1) - δ k| := by
  have hs := (h.small.pow 2).eventually_le_const (show (0 : ℝ) ^ 2 < 3 by norm_num)
  filter_upwards [hs, (tendsto_add_atTop_nat 1).eventually h.comparable,
    (tendsto_add_atTop_nat 2).eventually h.comparable] with k hk h1 h2
  let d := |δ (k + 1) - δ k|
  let s := Real.sqrt (1 + δ k ^ 2)
  have hd : 0 ≤ d := abs_nonneg _
  have hs1 : 1 ≤ s := Real.one_le_sqrt.mpr (by linarith [sq_nonneg (δ k)])
  have hs2 : s ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have he : 0 < E (k + 1) := by linarith [h.pos (k + 1)]
  have heq : G (k + 2) * s = d * G (k + 1) :=
    (div_eq_div_iff (h.pos (k + 1)).ne' (show 0 < s by linarith).ne').mp (h.recurrence k)
  change d / 8 ≤ _ ∧ _ ≤ 4 * d
  constructor
  · rw [le_div_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left h1.2 hd, mul_le_mul_of_nonneg_left hs2 (h.pos (k + 2)).le]
  · rw [div_le_iff₀ he]
    nlinarith [mul_le_mul_of_nonneg_left h1.1 hd, mul_le_mul_of_nonneg_left hs1 (h.pos (k + 2)).le]

theorem ratio_zero : Tendsto (fun k => E (k + 1) / E k) atTop (𝓝 0) := by
  have ht := (((h.small.comp (tendsto_add_atTop_nat 1)).sub h.small).abs).const_mul 4
  simp only [Function.comp_def, sub_self, abs_zero, mul_zero] at ht
  apply (tendsto_add_atTop_iff_nat 1).mp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (h.bounds.mono fun k hk => le_trans (by positivity) hk.1)
    (h.bounds.mono fun k hk => hk.2)

theorem two_step {m : ℝ} (hm : 0 < m)
    (hd : δ =O[atTop] (fun k => E k ^ m)) :
    (fun k => E (k + 2)) =o[atTop] (fun k => E k ^ (m + 1)) := by
  have h1 : (fun k => E (k + 1)) =o[atTop] E :=
    (isLittleO_iff_tendsto' (h.positive.mono fun _ hp hz => (hp.ne' hz).elim)).mpr h.ratio_zero
  have h2 : (fun k => E (k + 2) / E (k + 1)) =O[atTop] (fun k => E k ^ m) := by
    obtain ⟨C, hC, hc⟩ := hd.exists_pos
    apply IsBigO.of_bound (8 * C)
    filter_upwards [h.bounds, h.positive, (tendsto_add_atTop_nat 1).eventually h.positive,
      hc.bound, (tendsto_add_atTop_nat 1).eventually hc.bound,
      h.ratio_zero.eventually_le_const zero_lt_one] with k hb hp hq h3 h4 hr
    have h5 : E (k + 1) ≤ E k := by simpa using (div_le_iff₀ hp).mp hr
    have h6 := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hq.le h5 hm.le) hC.le
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hp.le m),
      abs_of_nonneg (Real.rpow_nonneg hq.le m)] at h3 h4 ⊢
    have hr0 : 0 ≤ E (k + 2) / E (k + 1) := le_trans (by positivity) hb.1
    rw [abs_of_nonneg hr0]
    linarith [abs_sub (δ (k + 1)) (δ k)]
  apply (h1.mul_isBigO h2).congr'
  · filter_upwards [(tendsto_add_atTop_nat 1).eventually h.positive] with k hk
    exact mul_div_cancel₀ _ hk.ne'
  · filter_upwards [h.positive] with k hk
    rw [Real.rpow_add_one hk.ne', mul_comm]

/-- No monotonicity or continuity is needed for the modulus in this step. -/
theorem failure {ω : ℝ → ℝ} (hw : ∀ t, 0 < t → 0 < ω t)
    (hi : ∃ᶠ k in atTop, ω (E (k + 1)) ≤ δ k ^ 2 ∧ |δ (k + 1)| ≤ |δ k| / 2) :
    UnboundedOften (fun k => E (k + 1) / (E k * ω (E k))) := by
  intro M
  rw [frequently_atTop]
  intro N
  let C := |M| + 1
  have hc : 0 < C := by unfold C; positivity
  have hs := (h.small.abs.const_mul (16 * C)).eventually_lt_const
    (show 16 * C * |(0 : ℝ)| < 1 by simp)
  obtain ⟨k, ⟨ha, hb⟩, hk, he, ⟨hl, _⟩, ht⟩ := (hi.and_eventually
    ((eventually_ge_atTop N).and (((tendsto_add_atTop_nat 1).eventually h.positive).and
      (h.bounds.and hs)))).exists
  have hp := hw _ he
  have hd : 0 < |δ k| := abs_pos.mpr (by
    intro hz
    rw [hz] at ha
    linarith)
  have hdiff := abs_sub_abs_le_abs_sub (δ k) (δ (k + 1))
  rw [abs_sub_comm] at hdiff
  have hsmall := mul_lt_mul_of_pos_right ht hd
  rw [mul_assoc, ← sq, sq_abs] at hsmall
  have hlt : C * ω (E (k + 1)) < E (k + 2) / E (k + 1) := by
    linarith [mul_le_mul_of_nonneg_left ha hc.le]
  refine ⟨k + 1, by omega, lt_trans (show M < C by unfold C; linarith [le_abs_self M]) ?_⟩
  change C < E (k + 2) / (E (k + 1) * ω (E (k + 1)))
  rw [div_mul_eq_div_div, lt_div_iff₀ hp]
  exact hlt

end ScalarData
end BFGS
