/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileOutside
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The curvature decreases with the horizontal coordinate on the return segment
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {x y : ℝ}

theorem large : 1e1000*W ≤ D := by norm_num [D,W]

theorem long : 1e30 ≤ W := by norm_num [W]

theorem eq_lam : lam*D = 1e20 := by unfold lam; linarith only [size.relation]

theorem inside (hx : |x-D| ≤ W) : D/2 ≤ x ∧ x ≤ 2*D := by
  constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,far,Wpos]

theorem inside_base (hx : |x-D| ≤ W) : |base x-lam| ≤ 1e-20*h := by
  have hd := (inside hx).1
  have hp : 0 < x := by linarith only [hd,far,Wpos]
  have hb : |1e20-x*lam| ≤ 1e-20*h*x := by
    rw [← eq_lam,mul_comm x,← mul_sub,abs_mul,abs_of_pos lampos,abs_sub_comm]
    apply le_trans (mul_le_mul_of_nonneg_left hx lampos.le)
    unfold lam
    linarith only [mul_le_mul_of_nonneg_left large hpos.le,
      mul_le_mul_of_nonneg_right hd hpos.le,mul_pos hpos Wpos]
  rw [base, div_sub' hp.ne',abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).mpr hb

theorem soft_right (hx : edge-2 ≤ x) (hu : x ≤ D+0.01) :
    999*h ≤ χ x ∧ χ x ≤ base x := by
  unfold χ
  have hi : |D+0.01-D| ≤ W := by
    rw [abs_le]
    constructor <;> linarith only [long]
  exact ⟨by linarith only [(abs_le.mp (inside_base hi)).1,
    base_mono (pos_x hx) hu,(wide_bounds x).1,show μ = lam-1000*h by rfl,hpos],
    add_le_of_nonpos_right (wide_bounds x).2⟩

theorem center_bound (hx : D-5 ≤ x) (hu : x ≤ D+0.01) :
    |χ x - 1000*h| ≤ 1e-12*h := by
  have hi : |x-D| ≤ W := by
    rw [abs_le]
    constructor <;> linarith only [long,hx,hu]
  have hh : |(x-D)/W| ≤ 1e-100 := by
    rw [abs_div,abs_of_pos Wpos]
    apply (div_le_iff₀ Wpos).mpr
    rw [abs_le]
    have ht : 6 ≤ 1e-100*W := by norm_num [W]
    constructor <;> linarith only [hx,hu,ht]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at ht
  have hw : μ*(1-p ((x-D)/W)) ≤ 1e-100*h := by
    have hl : 1-p ((x-D)/W) ≤ 3*1e-200 := by
      linarith only [p_local ((x-D)/W),ht]
    linarith only [mul_le_mul_of_nonneg_left hl mupos.le,mule,
      show lam = 1e80*h from rfl,hpos]
  rw [χ,abs_le]
  constructor
  · linarith only [(abs_le.mp (inside_base hi)).1,(wide_bounds x).1,hpos,
      show μ = lam-1000*h from rfl]
  unfold wide
  linarith only [hw,(abs_le.mp (inside_base hi)).2,hpos,show μ = lam-1000*h from rfl]

theorem plain (hx : x ≤ D/2) : χ x = base x := by
  have hi : W ≤ |x-D| := by linarith only [neg_le_abs (x-D),hx,far,Wpos]
  rw [χ,(wide_zero hi).1,add_zero]

theorem soft_mono (hy : edge-2 ≤ y) (h : y ≤ x) (hx : x ≤ D) : χ x ≤ χ y := by
  have hi : |(x-D)/W| ≤ |(y-D)/W| := by
    rw [abs_div,abs_div,abs_of_nonpos (sub_nonpos.mpr hx),
      abs_of_nonpos (sub_nonpos.mpr (h.trans hx))]
    exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
  unfold χ wide
  exact add_le_add (base_mono (pos_x hy) h)
    (mul_le_mul_of_nonpos_left (p_order hi) (neg_nonpos.mpr mupos.le))

theorem clamp_lip (x y : ℝ) :
    max (1-x^2) 0 - max (1-y^2) 0 ≤ 2*|x-y| := by
  rcases le_total 1 |x| with hx|hx
  · have he := pow_le_pow_left₀ (by norm_num) hx 2
    rw [sq_abs] at he
    rw [max_eq_right (show 1-x^2 ≤ 0 by linarith)]
    linarith only [le_max_right (1-y^2) 0,abs_nonneg (x-y)]
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at he
  rw [max_eq_left (show 0 ≤ 1-x^2 by linarith)]
  have hl := abs_sub_abs_le_abs_sub y x
  rw [abs_sub_comm y x] at hl
  rcases le_total 1 |y| with hy|hy
  · linarith only [hl,hy,sq_nonneg (1-|x|),sq_abs x,le_max_right (1-y^2) 0]
  have hn := mul_le_mul_of_nonneg_right hl (show 0 ≤ |x|+|y| by positivity)
  linarith only [hn,mul_le_mul_of_nonneg_right (add_le_add hx hy) (abs_nonneg (x-y)),
    sq_abs x,sq_abs y,le_max_left (1-y^2) 0]

theorem p_lip (x y : ℝ) : |p x-p y| ≤ 6*|x-y| := by
  let g (t : ℝ) := max (1-t^2) 0
  have ha (w : ℝ) : 0 ≤ g w := le_max_right _ _
  have hb (w : ℝ) : g w ≤ 1 :=
    max_le (by linarith only [sq_nonneg w]) zero_le_one
  have hf : 0 ≤ (g x)^2+g x*g y+(g y)^2 := by have := ha x; have := ha y; positivity
  have hg : (g x)^2+g x*g y+(g y)^2 ≤ 3 := by
    linarith only [pow_le_one₀ (ha x) (hb x) (n:=2),pow_le_one₀ (ha y) (hb y) (n:=2),
      mul_le_mul (hb x) (hb y) (ha y) zero_le_one]
  have hl : |g x-g y| ≤ 2*|x-y| := by
    have he := clamp_lip y x
    rw [abs_sub_comm y x] at he
    rw [abs_le]
    exact ⟨by unfold g; linarith only [he],clamp_lip _ _⟩
  change |(g x)^3-(g y)^3| ≤ _
  rw [show (g x)^3-(g y)^3 = (g x-g y)*((g x)^2+g x*g y+(g y)^2) by ring,
    abs_mul,abs_of_nonneg hf]
  linarith only [mul_le_mul hl hg hf (by positivity)]

theorem wide_lip (x y : ℝ) : |wide x-wide y| ≤ 1e-350*h*|x-y| := by
  rw [wide,wide,← mul_sub,abs_mul,abs_neg,abs_of_pos mupos]
  apply le_trans (mul_le_mul_of_nonneg_left (p_lip _ _) mupos.le)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos Wpos]
  have hl := mule
  unfold lam at hl
  unfold W
  linarith only [mul_le_mul_of_nonneg_right hl (abs_nonneg (x-y)),
    mul_nonneg hpos.le (abs_nonneg (x-y))]

theorem soft_flat (hl : edge ≤ x) (hu : x ≤ D+0.01)
    (hy : 0.67 ≤ x-y) (hy' : x-y ≤ 1.34) :
    |χ y-χ x| ≤ 1e-8*χ x := by
  have hxl : edge-2 ≤ x := by linarith
  have hyl : edge-2 ≤ y := by linarith
  have hp := pos_x hxl
  have hq := pos_x hyl
  have hi := base_mono hq (show y ≤ x by linarith)
  rcases le_total x (D/2) with hx|hx
  · rw [plain hx,plain (show y ≤ D/2 by linarith)]
    rw [abs_of_nonneg (sub_nonneg.mpr hi)]
    linarith only [base_close hyl hp (by linarith only [hy']),base_pos hp]
  have hs : D/3 ≤ y := by linarith only [size.long,hx,hy']
  have ht : base y ≤ 3e80*h := by
    unfold base
    apply (div_le_iff₀ hq).mpr
    linarith only [size.relation,mul_le_mul_of_nonneg_right hs hpos.le]
  have he : (base y-base x)*1e20 = (x-y)*base x*base y := by
    unfold base
    field_simp
  have hb : base y-base x ≤ 1e-20*h := by
    have ha := mul_le_mul (hi.trans ht) ht (base_pos hq).le (by have := hpos; positivity)
    linarith only [he,mul_le_mul_of_nonneg_right hy' (mul_pos (base_pos hp) (base_pos hq)).le,
      ha,mul_le_mul_of_nonneg_right hval hpos.le,hpos]
  have hw := wide_lip y x
  rw [abs_of_nonpos (show y-x ≤ 0 by linarith only [hy])] at hw
  have hc := (soft_right hxl hu).1
  unfold χ at hc ⊢
  rw [abs_le]
  constructor <;> linarith only [hc,hb,hi,hpos,(abs_le.mp hw).1,(abs_le.mp hw).2,
    mul_le_mul_of_nonneg_right hy' hpos.le]

end Profile

end AcceleratedCubic.Excursion
