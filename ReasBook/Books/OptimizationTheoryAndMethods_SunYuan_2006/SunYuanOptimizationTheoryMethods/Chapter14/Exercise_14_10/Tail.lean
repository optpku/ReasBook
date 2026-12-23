/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Phase

/-! # All subsequent trials solve the model on the full box -/

noncomputable section

namespace SunYuan1410

namespace Phase

variable {z : Phase} {b : ℝ}

theorem Valid.point_norm (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64) :
    z.y ≤ ‖(z.stage b).point‖ ∧ ‖(z.stage b).point‖ ≤ 2*z.y := by
  have hy := h.pos.trans_le h.radius
  have hk : 0 < z.k := by linarith [h.lower]
  have hx : |(z.stage b).x| ≤ z.y := by
    change |(1+b)*(z.y^2-z.k*z.r^2)| ≤ _
    rw [abs_mul, abs_of_pos (show 0 < 1+b by linarith)]
    have hkr : z.k*z.r^2 ≤ 16*z.y^2 := by
      have := h.pos
      gcongr
      · exact h.upper
      · exact h.radius
    have he : |z.y^2-z.k*z.r^2| ≤ 16*z.y^2 := by
      rw [abs_le]
      constructor <;> nlinarith only [hkr, sq_nonneg z.y, mul_nonneg hk.le (sq_nonneg z.r)]
    exact (mul_le_mul (show 1+b ≤ 2 by linarith) he (abs_nonneg _) (by norm_num)).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left h.small hy.le, hy])
  constructor
  · have hl := PiLp.norm_apply_le (p := 2) (z.stage b).point 1
    rw [Real.norm_eq_abs] at hl
    exact (le_abs_self _).trans hl
  · refine (exercise1410Norm_le_sumAbsCoords _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    change |(z.stage b).x| + |z.y| ≤ _
    rw [abs_of_pos hy]
    linarith

theorem Valid.horizontal (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64) :
    |(z.stage b).u| ≤ z.r := by
  have hr := h.pos
  have hk : 0 < z.k := by linarith [h.lower]
  have hy := hr.trans_le h.radius
  have he : |z.k*z.r-2*z.y| ≤ 1/2 := by
    have hkr : z.k*z.r ≤ 16*z.y :=
      mul_le_mul h.upper h.radius hr.le (by norm_num)
    rw [abs_le]
    constructor <;> linarith [h.small, mul_pos hk hr]
  change |(1+b)*(z.k*z.r^2-2*z.y*z.r)| ≤ _
  rw [show z.k*z.r^2-2*z.y*z.r = (z.k*z.r-2*z.y)*z.r by ring, abs_mul, abs_mul,
    abs_of_pos (show 0 < 1+b by linarith), abs_of_pos hr, ← mul_assoc]
  apply mul_le_of_le_one_left hr.le
  exact (mul_le_mul (show 1+b ≤ 2 by linarith) he (abs_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem tie (z : Phase) (b : ℝ) :
    (z.stage b).x + (z.stage b).u = (1+b)*(z.y^2+2*z.y*(-z.r)) := by
  dsimp [stage]
  ring

theorem trial_model (z : Phase) (b : ℝ) :
    model b (z.stage b).x z.y b (z.stage b).u (-z.r) = 1+b*(z.y-z.r)^2 := by
  rw [model, value_tie (tie z b)]
  ring

theorem Valid.pred (h : z.Valid b) (hb : 0 < b) :
    (z.stage b).pred b = z.gain b * z.r := by
  have hk : 0 < z.k := by linarith [h.lower]
  have he : (z.stage b).x ≤ (1+b)*z.y^2 :=
    mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by linarith)
  change val b (z.stage b).x (z.y^2) -
    model b (z.stage b).x z.y (coeff b half) (z.stage b).u (-z.r) = _
  rw [value_second he, coeff_half, trial_model]
  dsimp [stage, gain]
  ring

theorem Valid.ratio_eq (h : z.Valid b) (hb : 0 < b) :
    (z.stage b).ratio b = z.ratio b := by
  have he : (z.stage b).x + (z.stage b).u ≤ (1+b)*(z.y + -z.r)^2 := by
    rw [tie]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    nlinarith [sq_nonneg z.r]
  have ha : (z.stage b).actual b = (z.gain b - (1+b)*z.r) * z.r := by
    have hp := h.pred hb
    change val b (z.stage b).x (z.y^2) -
      model b (z.stage b).x z.y (coeff b half) (z.stage b).u (-z.r) = _ at hp
    rw [coeff_half, trial_model] at hp
    change val b (z.stage b).x (z.y^2) -
      val b ((z.stage b).x + (z.stage b).u) ((z.y + -z.r)^2) = _
    rw [value_second he, tie]
    linarith only [hp]
  rw [Stage.ratio, ha, h.pred hb, mul_div_mul_right _ _ h.pos.ne']
  rfl

theorem Valid.step (h : z.Valid b) (hb : 0 < b) (hs : b ≤ 1/64) :
    Step b (z.stage b) ((z.next b).stage b) := by
  have hr := h.pos
  have hu := h.horizontal hb hs
  have hv : |-z.r| = z.r := by rw [abs_neg, abs_of_pos hr]
  refine ⟨hr, hu, hv, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v _ hv'
    change model b (z.stage b).x z.y (coeff b half) (z.stage b).u (-z.r) ≤
      model b (z.stage b).x z.y (coeff b half) u v
    rw [coeff_half, trial_model, model]
    have h₁ : 0 ≤ z.y-z.r := sub_nonneg.mpr h.radius
    change |v| ≤ z.r at hv'
    have h₂ : z.y-z.r ≤ z.y+v := by linarith [(abs_le.mp hv').1]
    have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁ h₂ 2) hb.le
    linarith only [ht, value_average b ((z.stage b).x+u) (z.y^2+2*z.y*v)]
  · rw [h.pred hb]
    exact mul_pos (h.gain_pos hb) hr
  · rw [h.ratio_eq hb]
    change (z.next b).r = newRadius z.r (z.ratio b)
    unfold newRadius next
    split_ifs <;> first | rfl | linarith
  · rw [h.ratio_eq hb]
    intro hp
    have hc : KKT b (z.stage b).x z.y b z.r (z.stage b).u (-z.r) half := by
      apply kkt_of_tie hr hu hv (tie z b)
      have hh := mul_nonneg (mul_nonneg (show 0 ≤ 2*b by positivity)
        (sub_nonneg.mpr h.radius)) hr.le
      linarith only [hh]
    change _ ∧ _ ∧ KKT b _ z.y (coeff b half) z.r _ (-z.r) half
    rw [coeff_half]
    refine ⟨?_, ?_, hc⟩
    · rw [tie]
      unfold next
      rw [if_neg hp.not_ge]
      split_ifs <;> dsimp [stage] <;> ring
    · unfold next
      rw [if_neg hp.not_ge]
      split_ifs <;> dsimp [stage] <;> ring
  · rw [h.ratio_eq hb]
    intro hp
    have he := h.reject hb hp
    unfold next
    rw [if_pos hp]
    refine ⟨?_, rfl, rfl⟩
    dsimp [stage]
    rw [he]
    ring

end Phase
end SunYuan1410
