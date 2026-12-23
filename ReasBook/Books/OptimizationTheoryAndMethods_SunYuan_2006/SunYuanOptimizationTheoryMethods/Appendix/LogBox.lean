/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Appendix.ExpBounds

/-!
# Scalar lower certificate for the revised Problem 2.14
-/

noncomputable section

namespace SunYuan.TestFunctions

open Real

namespace LogBox

def barrier (x : ℝ) := log (x-2)^2 + log (10-x)^2

theorem log7 : log 7 ∈ Set.Icc 1.9459101490552 1.9459101490555 := by
  have ha : exp 1.9459101490552 ∈ Set.Icc 6.999999999999192 6.999999999999227 := by
    refine ExpBounds.bracket _ _ _ 1.030871793888488028 1.030871793888488042 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  have hb : exp 1.9459101490555 ∈ Set.Icc 7.000000000001292 7.000000000001327 := by
    refine ExpBounds.bracket _ _ _ 1.030871793888492858 1.030871793888492872 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  exact ⟨(le_log_iff_exp_le (by norm_num)).mpr (le_trans ha.2 (by norm_num)),
    (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) hb.1)⟩

theorem logA : log 7.35026583307 ∈ Set.Icc 1.9947364803352 1.9947364803355 := by
  have ha : exp 1.9947364803352 ∈ Set.Icc 7.350265833069005 7.35026583306904 := by
    refine ExpBounds.bracket _ _ _ 1.031658557836486968 1.031658557836486982 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  have hb : exp 1.9947364803355 ∈ Set.Icc 7.350265833071211 7.350265833071246 := by
    refine ExpBounds.bracket _ _ _ 1.031658557836491808 1.031658557836491822 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  exact ⟨(le_log_iff_exp_le (by norm_num)).mpr (le_trans ha.2 (by norm_num)),
    (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) hb.1)⟩

theorem logB : log 0.64973416693 ∈ Set.Icc (-0.4311919736991) (-0.4311919736988) := by
  have ha : exp (-0.4311919736991) ∈ Set.Icc 0.649734166929904 0.649734166929909 := by
    refine ExpBounds.bracket _ _ _ 0.993285270634137298 0.993285270634137312 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  have hb : exp (-0.4311919736988) ∈ Set.Icc 0.649734166930099 0.649734166930104 := by
    refine ExpBounds.bracket _ _ _ 0.993285270634141958 0.993285270634141972 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  exact ⟨(le_log_iff_exp_le (by norm_num)).mpr (le_trans ha.2 (by norm_num)),
    (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) hb.1)⟩

theorem logA₀ : log 7.35025655 ∈ Set.Icc 1.9947352173773 1.9947352173776 := by
  have ha : exp 1.9947352173773 ∈ Set.Icc 7.350256549998567 7.350256549998602 := by
    refine ExpBounds.bracket _ _ _ 1.031658537478028958 1.031658537478028972 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  have hb : exp 1.9947352173776 ∈ Set.Icc 7.350256550000772 7.350256550000807 := by
    refine ExpBounds.bracket _ _ _ 1.031658537478033788 1.031658537478033802 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  exact ⟨(le_log_iff_exp_le (by norm_num)).mpr (le_trans ha.2 (by norm_num)),
    (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) hb.1)⟩

theorem logB₀ : log 0.64974345 ∈ Set.Icc (-0.4311776863118) (-0.4311776863115) := by
  have ha : exp (-0.4311776863118) ∈ Set.Icc 0.649743449999904 0.649743449999909 := by
    refine ExpBounds.bracket _ _ _ 0.993285492375589568 0.993285492375589582 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  have hb : exp (-0.4311776863115) ∈ Set.Icc 0.649743450000099 0.649743450000104 := by
    refine ExpBounds.bracket _ _ _ 0.993285492375594218 0.993285492375594232 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      norm_num [ExpBounds.taylor]
  exact ⟨(le_log_iff_exp_le (by norm_num)).mpr (le_trans ha.2 (by norm_num)),
    (log_le_iff_le_exp (by norm_num)).mpr (le_trans (by norm_num) hb.1)⟩


theorem upper_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * (log y - log x) ≤ y - x := by
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne', le_sub_iff_add_le, le_div_iff₀ hx] at hl
  linarith

theorem far {x : ℝ} (hn : 0 ≤ x) (hx : x ≤ 9) : -4.57 ≤ barrier x - x^2/10 := by
  unfold barrier
  by_cases hm : x ≤ 6.5
  · linarith only [sq_nonneg (log (x-2)),sq_nonneg (log (10-x)),
      mul_nonneg hn (sub_nonneg.mpr hm),hm]
  have hp : 0 < x-2 := by linarith
  have hq : 1.94 + (x-9)*2/9 ≤ log (x-2) := by
    apply le_of_mul_le_mul_left _ hp
    have hl : 1.94 ≤ log 7 := le_trans (by norm_num) log7.1
    linarith only [upper_log hp (by norm_num : (0:ℝ) < 7), mul_le_mul_of_nonneg_left hl hp.le,
      mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (sub_nonneg.mpr hx)]
  linarith only [sq_nonneg (log (x-2)-1.94),sq_nonneg (log (10-x)),hq,hx,
    mul_nonneg (sub_nonneg.mpr (le_of_not_ge hm)) (sub_nonneg.mpr hx)]

theorem large_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hl : y ≤ 1) (h : x ≤ y) :
    y-x ≤ log y-log x := by
  linarith only [upper_log hy hx,
    mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr (log_le_log hx h))]

theorem small_sq {x y : ℝ} (hx : x ∈ Set.Ioc 0 1) (hy : y ∈ Set.Ioc 0 1) :
    (x-y)^2 ≤ (log x-log y)^2 := by
  rcases le_total y x with h|h
  · exact pow_le_pow_left₀ (sub_nonneg.mpr h) (large_gap hy.1 hx.1 hx.2 h) _
  · rw [← neg_sq, ← neg_sq (log _ - log _), neg_sub, neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (large_gap hx.1 hy.1 hy.2 h) _

def a : ℝ := 7.35026583307
def b : ℝ := 0.64973416693
def t : ℝ := 9.35026583307

theorem a_pos : 0 < a := by norm_num [a]
theorem b_pos : 0 < b := by norm_num [b]

theorem left_bound {u : ℝ} (hu : 7 ≤ u) :
    log a^2 + (2*log a/a)*(u-a) - 0.1*(u-a)^2 ≤ log u^2 := by
  have hp : 0 < u := by linarith
  have hh : log a + (u-a)/a - 0.021*(u-a)^2 ≤ log u := by
    apply le_of_mul_le_mul_left _ hp
    have hg := upper_log hp a_pos
    have hz := mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (u-a))
    have hs := sq_nonneg (u-a)
    norm_num [a] at hg hz hs ⊢
    linarith only [hg,hz,hs]
  have hl : 0 ≤ log a := log_nonneg (by norm_num [a])
  have hh' := mul_le_mul_of_nonneg_left hh hl
  have hk : log a ≤ 2 := le_trans logA.2 (by norm_num)
  simp only [div_eq_mul_inv] at hh' ⊢
  linarith only [hh',sq_nonneg (log u-log a),sq_nonneg (u-a),
    mul_le_mul_of_nonneg_right hk (sq_nonneg (u-a))]

theorem right_bound {v : ℝ} (hv : v ∈ Set.Ioc 0 1) :
    log b^2 + (2*log b/b)*(v-b) + (v-b)^2 ≤ log v^2 := by
  have hl : log b ≤ 0 := log_nonpos b_pos.le (by norm_num [b])
  have hh := mul_le_mul_of_nonpos_left (upper_log b_pos hv.1) hl
  have hk := small_sq hv (show b ∈ Set.Ioc 0 1 from ⟨b_pos,by norm_num [b]⟩)
  apply le_of_mul_le_mul_left _ b_pos
  rw [mul_add,mul_add,← mul_assoc b (2*log b/b),mul_div_cancel₀ _ b_pos.ne']
  linarith only [hh,mul_le_mul_of_nonneg_left hk b_pos.le]

theorem near {x : ℝ} (hl : 9 ≤ x) (hu : x ≤ 9.999) :
    -4.577846970747 ≤ barrier x - x^2/10 := by
  have h₁ := left_bound (show 7 ≤ x-2 by linarith)
  have h₂ := right_bound (show 10-x ∈ Set.Ioc 0 1 from ⟨by linarith,by linarith⟩)
  let w := 2*log a/a - 2*log b/b - t/5
  have hw : w^2 ≤ 0.00000000000000000001 := by
    have hb : w ∈ Set.Icc (-0.0000000001) 0.0000000001 := by
      norm_num [w,a,b,t]
      constructor <;> linarith only [logA.1,logA.2,logB.1,logB.2]
    linarith only [mul_nonneg (sub_nonneg.mpr hb.1) (sub_nonneg.mpr hb.2)]
  have hg : -4.577846970746 ≤ log a^2 + log b^2 - t^2/10 := by
    have ha : 1.9947364803352^2 ≤ log a^2 :=
      pow_le_pow_left₀ (by norm_num) logA.1 _
    have hb : 0.4311919736988^2 ≤ log b^2 := by
      rw [← neg_sq (log b)]
      exact pow_le_pow_left₀ (by norm_num) (by unfold b; linarith only [logB.2]) _
    unfold t
    linarith only [ha,hb]
  have hd : log a^2 + log b^2 - t^2/10 + w*(x-t) + 0.8*(x-t)^2 ≤
      barrier x - x^2/10 := by
    unfold barrier
    dsimp [w,a,b,t] at *
    linarith only [h₁,h₂]
  linarith only [hg,hd,hw,sq_nonneg (x-t+w),sq_nonneg (x-t)]

end LogBox

end SunYuan.TestFunctions
