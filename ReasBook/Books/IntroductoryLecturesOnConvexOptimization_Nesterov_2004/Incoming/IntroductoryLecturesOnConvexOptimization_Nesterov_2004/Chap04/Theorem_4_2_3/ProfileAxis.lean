/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileScale
import ReasLib.Analysis.Convex.GradientStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine regions and a critical point for small positive tilts
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace

def drop : ℝ := 2e20+5e26*h^3
def gate : ℝ := D+2*W
def margin : ℝ := 5e25*h^3

theorem drop_bounds : 2e20 ≤ drop ∧ drop ≤ 3e20 := by
  norm_num [drop,h]

theorem margin_pos : 0 < margin := by
  have := hpos
  unfold margin
  positivity

variable {x J c η : ℝ}

theorem left_field (hx : x ≤ -2*R) :
    (field x 0).gx = -drop ∧ (field x 0).gy = 0 ∧
    (field x 0).xx = 0 ∧ (field x 0).xy = 0 := by
  have hs : x<0 := by linarith only [hx,Rpos]
  have hr : radius x 0 = -x := by
    simp [radius,Real.sqrt_sq_eq_abs,abs_of_neg hs]
  have hp : R < -x := by linarith only [hx,Rpos]
  obtain ⟨hq,hd⟩ := q_left hs.le
  obtain ⟨ht,hu,_⟩ := tiny_zero
    (show 0.5 ≤ |x-D| by linarith only [hs,far,Wpos,neg_le_abs (x-D)])
  have hn := hs.ne
  simp [field,px,py,pxx,pxy,hr,capGrad,capRank,if_neg hp.not_ge,hq,hd,ht,hu,
    smooth,ds,do₁,oscillation,drop]
  field_simp
  ring_nf
  simp

theorem outer_gate (hx : D+W ≤ x) : edge-2 ≤ x ∧ 0.5 ≤ |x-D| := by
  have hw : 1 ≤ W := by norm_num [W]
  unfold edge
  constructor <;> linarith only [hx,far,hw,le_abs_self (x-D)]

theorem right_field (hx : gate ≤ x) :
    (field x 0).gx = 0 ∧ (field x 0).gy = 0 ∧
    (field x 0).xx = 0 ∧ (field x 0).xy = 0 := by
  obtain ⟨he,ht⟩ := outer_gate (show D+W ≤ x by unfold gate at hx; linarith only [hx,Wpos])
  obtain ⟨hu,hv,ha,hb,_⟩ := axis_field he
  obtain ⟨_,hq,hd⟩ := q_right hx
  obtain ⟨ht',hu',_⟩ := tiny_zero ht
  exact ⟨hu.trans hq,hv.trans ht',ha.trans hd,hb.trans hu'⟩

theorem gate_pos : 0 < gate := by unfold gate; linarith only [far,Wpos]

theorem value_gate : object (gate • axial) = 0 := by
  have hx : R < gate := by norm_num [gate,D,W,R]
  have h₁ := (q_right (le_refl gate)).1
  simp [object,F,smooth,oscillation,capValue,radius,Real.sqrt_sq gate_pos.le,
    if_neg hx.not_ge,h₁]

theorem dq_start : dq (D+W) = -margin := by
  have he : 1 ≤ W := by norm_num [W]
  have hw := (hat_right (by norm_num : (0:ℝ) ≤ 1) he).2.1
  rw [dq,add_sub_cancel_left,div_self Wpos.ne',hw,margin]
  norm_num [dhat]
  ring

theorem critical (hη : 0 ≤ η) (hu : η ≤ margin) :
    ∃ x ∈ Set.Icc (D+W) gate, grad (x • axial) + η • axial = 0 := by
  have hd : Continuous dq := continuous_iff_continuousAt.mpr fun u => (dq_deriv u).continuousAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc
    (show D+W ≤ gate by unfold gate; linarith only [Wpos]) hd.continuousOn
    (show -η ∈ Set.Icc (dq (D+W)) (dq gate) by
      rw [dq_start,(q_right (le_refl gate)).2.1]
      exact ⟨neg_le_neg hu,neg_nonpos.mpr hη⟩)
  obtain ⟨h₁,h₂⟩ := outer_gate hx.1
  obtain ⟨hu,hv,_⟩ := axis_field h₁
  refine ⟨x,hx,?_⟩
  apply two <;> simp [grad,jet,hu,hv,he,(tiny_zero h₂).1]

theorem unzoom_axis (hJ : 0 < J) (c u : ℝ) :
    zoom J c ((c+u/J) • axial) = u • axial := by
  rw [zoom_line,add_sub_cancel_left,mul_div_cancel₀ _ hJ.ne']

theorem optimizer (hJ : 0 < J) (hc : 0 ≤ c) (hη : 0 ≤ η) (hu : η ≤ margin) :
    ∃ z, IsMinOn (scaled J c η) Set.univ z ∧
      ‖z‖ ≤ c+gate/J ∧ scaled J c η z ≤ (J^3)⁻¹*(η*gate) := by
  obtain ⟨u,hu,hg⟩ := critical hη hu
  have hp : 0 ≤ u := by linarith only [hu.1,far,Wpos]
  let z := (c+u/J) • axial
  have hz : ∇ (scaled J c η) z = 0 := by
    rw [scaled_grad hJ]
    dsimp only [z]
    rw [unzoom_axis hJ,hg,smul_zero]
  have hm : IsMinOn (scaled J c η) Set.univ z := by
    intro y _
    have hd := ((scaled_regular J c η).differentiable (by norm_num) z).hasGradientAt
    have hs := ReasLib.Analysis.Convex.gradient_support (scaled_convex hJ) hd y
    rw [hz,inner_zero_left,add_zero] at hs
    exact hs
  refine ⟨z,hm,?_,?_⟩
  · dsimp only [z]
    rw [norm_smul,norm_axial,mul_one,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right hu.2 hJ.le)
  have hv := hm (Set.mem_univ ((c+gate/J) • axial))
  change scaled J c η z ≤ scaled J c η ((c+gate/J) • axial) at hv
  simpa only [scaled,tilt,unzoom_axis hJ,value_gate,PiLp.smul_apply,smul_eq_mul,axial_zero,
    mul_one,zero_add] using hv

end Profile

end AcceleratedCubic.Excursion
