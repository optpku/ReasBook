/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfilePlane
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fréchet derivatives of the radial cap, including the origin
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Filter Topology

private theorem quad_rem {f : Plane → ℝ} {L : Plane →L[ℝ] ℝ}
    (h : ∀ p : Plane, ‖p‖ ≤ R → |f p-f 0-L p| ≤ ‖p‖^2) : HasFDerivAt f L 0 := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [Metric.ball_mem_nhds (0:Plane) (lt_min Rpos he)] with p hp
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hp
  simp only [sub_zero,Real.norm_eq_abs]
  exact (h p hp.1.le).trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hp.2.le (norm_nonneg _))

theorem cap_value_rate (p : Plane) :
    HasFDerivAt (fun u : Plane => capValue ‖u‖)
      (row (capGrad ‖p‖*p 0) (capGrad ‖p‖*p 1)) p := by
  by_cases h : p=0
  · subst p
    apply quad_rem
    intro x hx
    have hp := Rpos
    simp only [row_apply,PiLp.zero_apply,mul_zero,zero_mul,add_zero,sub_zero,norm_zero]
    rw [capValue,if_pos hx,capValue,if_pos hp.le]
    have hn := norm_nonneg x
    have hh := mul_le_mul_of_nonneg_right hx (sq_nonneg ‖x‖)
    unfold R at hh ⊢
    rw [abs_le]
    constructor <;> linarith only [hh,pow_nonneg hn 3,sq_nonneg ‖x‖]
  have hp := norm_pos_iff.mpr h
  apply deriv_row ((cap_deriv _ hp).comp_hasFDerivAt (f:=fun x : Plane => ‖x‖) p (norm_gradient h))
  intro u
  simp only [smul_apply,smul_eq_mul,row_apply]
  field_simp

theorem cap_coord_rate (p : Plane) (i : Fin 2) :
    HasFDerivAt (fun u : Plane => capGrad ‖u‖*u i)
      ((capGrad ‖p‖) • atCoord i -
        (capRank ‖p‖*p i) • row (p 0) (p 1)) p := by
  by_cases h : p=0
  · subst p
    apply quad_rem
    intro x hx
    have hp := Rpos
    simp only [norm_zero,PiLp.zero_apply,mul_zero,zero_smul,sub_zero,
      smul_apply,smul_eq_mul,atCoord_apply]
    rw [capGrad,if_pos hx,capGrad,if_pos hp.le]
    have he : (2/R-‖x‖/R^2)*x i-(2/R-0/R^2)*x i = -(‖x‖/R^2)*x i := by ring
    rw [he,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ ‖x‖/R^2)]
    have hi := mul_le_mul_of_nonneg_left (coord_le x i) (norm_nonneg x)
    unfold R
    linarith only [hi,sq_nonneg ‖x‖]
  have hp := norm_pos_iff.mpr h
  have hr := (capGrad_deriv _ hp).comp_hasFDerivAt (f:=fun x : Plane => ‖x‖) p
    (norm_gradient h)
  convert hr.mul (deriv_coord p i) using 1 <;> try rfl
  ext u
  simp only [smul_apply,add_apply,
    sub_apply,smul_eq_mul,atCoord_apply,row_apply,Function.comp_apply]
  field_simp
  ring

theorem value_part (p : Plane) :
    HasFDerivAt (fun u : Plane => 1e20*(capValue (radius (u 0) (u 1))-u 0))
      (row (px (p 0) (p 1)) (py (p 0) (p 1))) p := by
  simp_rw [← norm_radius]
  apply deriv_row (((cap_value_rate p).sub (deriv_coord p 0)).const_mul 1e20)
  intro u
  simp [px,py,← norm_radius]
  ring

theorem first_part (p : Plane) :
    HasFDerivAt (fun u : Plane => px (u 0) (u 1))
      (row (pxx (p 0) (p 1)) (pxy (p 0) (p 1))) p := by
  unfold px
  simp_rw [← norm_radius]
  apply deriv_row (((cap_coord_rate p 0).sub_const 1).const_mul 1e20)
  intro u
  simp [pxx,pxy,← norm_radius]
  ring

theorem second_part (p : Plane) :
    HasFDerivAt (fun u : Plane => py (u 0) (u 1))
      (row (pxy (p 0) (p 1)) (pyy (p 0) (p 1))) p := by
  unfold py
  simp_rw [← norm_radius]
  apply deriv_row ((cap_coord_rate p 1).const_mul 1e20)
  intro u
  simp [pxy,pyy,← norm_radius]
  ring

end Profile

end AcceleratedCubic.Excursion
