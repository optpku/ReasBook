/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positivity of the planar Hessian candidate
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

def Semidef (A B C : ℝ) : Prop :=
  ∀ u v : ℝ, 0 ≤ A*u^2+2*B*u*v+C*v^2

theorem frame {A B C : ℝ} (hc : 0 < C) (h : B^2 ≤ A*C) :
    Semidef A B C := by
  intro u v
  apply (mul_le_mul_iff_left₀ hc).mp
  linarith only [sq_nonneg (v*C+B*u),mul_le_mul_of_nonneg_right h (sq_nonneg u)]

theorem add_frame {A B C a' b' c' : ℝ}
    (h : Semidef A B C) (h' : Semidef a' b' c') :
    Semidef (A+a') (B+b') (C+c') := by
  intro u v
  linarith only [h u v,h' u v]

theorem cap_nonneg (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ capRank r ∧ 0 ≤ capGrad r-capRank r*r^2 := by
  have hp := Rpos
  unfold capRank capGrad
  split_ifs with h₁
  · rcases hr.eq_or_lt with he|he
    · rw [← he]
      simp only [zero_mul,div_zero,zero_div,sub_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
      exact ⟨le_rfl,by positivity⟩
    exact ⟨by positivity,by field_simp; linarith only [h₁]⟩
  have hi : 0 < r := by linarith only [hp,h₁]
  exact ⟨by positivity,by field_simp; linarith⟩

theorem radial_pos (x y : ℝ) : Semidef (pxx x y) (pxy x y) (pyy x y) := by
  intro u v
  obtain ⟨hk,hq⟩ := cap_nonneg (radius x y) (Real.sqrt_nonneg _)
  rw [rsq] at hq
  unfold pxx pxy pyy
  linarith only [mul_nonneg hq (sq_nonneg u),mul_nonneg hq (sq_nonneg v),
    mul_nonneg hk (sq_nonneg (x*v-y*u))]

variable {x y : ℝ}

theorem cross_cost (x y : ℝ) :
    ((field x y).xy-pxy x y)^2 ≤ h*ddq x := by
  have hl : (dw x*ds y)^2 ≤ 0.1*h*ddq x := by
    rcases le_total W |x-D| with hx|hx
    · rw [(wide_zero hx).2.1,zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact mul_nonneg (by have := hpos; positivity) (ddq_bounds x).1
    have ha := pow_le_pow_left₀ (abs_nonneg _) (soft_cross x y) 2
    rw [sq_abs] at ha
    have hb := ddq_soft hx
    unfold W at hb
    linarith only [ha,mul_le_mul_of_nonneg_left hb hpos.le,pow_pos hpos 4]
  have ht : (dt x*do₁ y)^2 ≤ 0.1*h*ddq x := by
    rcases le_total 0.5 |x-D| with hx|hx
    · rw [(tiny_zero hx).2.1,zero_mul,zero_pow (by norm_num : (2:ℕ) ≠ 0)]
      exact mul_nonneg (by have := hpos; positivity) (ddq_bounds x).1
    have ha := pow_le_pow_left₀ (abs_nonneg _) (pulse_cross x y) 2
    rw [sq_abs] at ha
    linarith only [ha,mul_le_mul_of_nonneg_left (ddq_sharp hx) hpos.le,pow_pos hpos 4]
  dsimp [field]
  linarith only [hl,ht,mul_nonneg hpos.le (ddq_bounds x).1,sq_nonneg (dw x*ds y-dt x*do₁ y)]

theorem extra_pos (x y : ℝ)
    (hh : 990*h ≤ (field x y).yy-pyy x y) :
    Semidef (field x y).xx (field x y).xy (field x y).yy := by
  have ha : 0.98*ddq x ≤ (field x y).xx-pxx x y := by linarith only [positive_x x y]
  have hi := mul_le_mul ha hh (by have := hpos; positivity)
    (show 0 ≤ (field x y).xx-pxx x y by linarith only [ha,(ddq_bounds x).1])
  have he : Semidef ((field x y).xx-pxx x y) ((field x y).xy-pxy x y)
      ((field x y).yy-pyy x y) := by
    apply frame (by linarith only [hh,hpos])
    linarith only [hi,cross_cost x y,mul_nonneg hpos.le (ddq_bounds x).1]
  have ht := add_frame he (radial_pos x y)
  rwa [sub_add_cancel,sub_add_cancel,sub_add_cancel] at ht

theorem inside_pos (hx : |x-D| ≤ W) (hy : |y| ≤ 2*lam) :
    Semidef (field x y).xx (field x y).xy (field x y).yy := by
  have hi := (inside hx).1
  have ht : edge-2 ≤ x := by linarith only [hi,size.half]
  have hc : 999*h ≤ χ x := by
    unfold χ
    linarith only [(abs_le.mp (inside_base hx)).1,(wide_bounds x).1,hpos,
      show μ = lam-1000*h from rfl]
  have hv : 990*h ≤ (field x y).yy := by
    linarith only [(abs_le.mp (soft_yy ht y)).1,(abs_le.mp (tiny_curvature x y)).1,
      hc,abs_nonneg y,hpos]
  have hh := positive_x x y
  have hu := pxx_nonneg ht y
  have hq := (ddq_bounds x).1
  have hk := cross_bound ht y
  have hl := lampos
  have hw := pow_le_pow_left₀ (base_pos (pos_x ht)).le (size.early hi) 2
  have hp : |pxy x y| ≤ 8*lam^3/1e20 := by
    refine hk.trans ?_
    have he := mul_le_mul hw hy (abs_nonneg _) (sq_nonneg _)
    unfold lam
    unfold lam at he
    linarith only [he]
  have hb : (pxy x y)^2 ≤ h*ddq x := by
    have he := pow_le_pow_left₀ (abs_nonneg _) hp 2
    rw [sq_abs] at he
    unfold lam at he
    have hb' := ddq_soft hx
    unfold W at hb'
    linarith only [he,mul_le_mul_of_nonneg_left hb' hpos.le,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le hval 2) (pow_pos hpos 4).le,
      pow_pos hpos 4]
  apply frame (by linarith only [hv,hpos])
  have hau : 0.98*ddq x ≤ (field x y).xx := by linarith only [hu,hh]
  have hi' := mul_le_mul hau hv (by have := hpos; positivity)
    (show 0 ≤ (field x y).xx by linarith only [hau,hq])
  linarith only [hi',hb,cross_cost x y,mul_nonneg hpos.le hq,
    sq_nonneg ((field x y).xy-2*pxy x y)]

theorem field_psd (x y : ℝ) : Semidef (field x y).xx (field x y).xy (field x y).yy := by
  rcases le_total W |x-D| with hx|hx
  · obtain ⟨h₁,h₂,h₃⟩ := wide_zero hx
    obtain ⟨h₄,h₅,h₆⟩ := tiny_zero
      (show 0.5 ≤ |x-D| by linarith only [hx,long])
    intro u v
    simp only [field,h₁,h₂,h₃,h₄,h₅,h₆,zero_mul,add_zero]
    linarith only [radial_pos x y u v,mul_nonneg (ddq_bounds x).1 (sq_nonneg u),
      mul_nonneg (abs_nonneg y) (sq_nonneg v)]
  rcases le_total |y| (2*lam) with hy|hy
  · exact inside_pos hx hy
  apply extra_pos
  have h₁ := mul_le_mul (wide_abs x) (dds_abs y) (abs_nonneg _) lampos.le
  rw [← abs_mul] at h₁
  have ht : 990*h ≤ 0.9*lam := by unfold lam; linarith only [hpos]
  dsimp only [field]
  linarith only [hy,ht,(abs_le.mp h₁).1,(abs_le.mp (tiny_curvature x y)).1,hpos]

end Profile

end AcceleratedCubic.Excursion
