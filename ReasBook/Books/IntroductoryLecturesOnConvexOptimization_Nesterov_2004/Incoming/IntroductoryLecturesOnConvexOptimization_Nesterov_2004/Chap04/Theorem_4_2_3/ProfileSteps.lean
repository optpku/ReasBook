/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileLanding
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact axial cubic steps inside either affine region
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Real CubicComparison
open scoped Gradient RealInnerProductSpace

structure LineData (f : Plane → ℝ) (u g : ℝ) : Prop where
  gradient : ∇ f (u • axial) = g • axial
  curvature : hessian f (u • axial) axial = 0

variable {J c η u g ρ σ : ℝ} {f : Plane → ℝ}

theorem line_data (hJ : 0 < J) {x : ℝ} (hx : x=J*(u-c))
    (h : (field x 0).gx = g ∧ (field x 0).gy = 0 ∧
      (field x 0).xx = 0 ∧ (field x 0).xy = 0) :
    LineData (scaled J c η) u ((J^2)⁻¹*(g+η)) := by
  obtain ⟨hg,hv,ha,hb⟩ := h
  constructor
  · rw [scaled_grad hJ]
    apply two <;> simp [grad,jet,zoom_line,← hx,hg,hv,mul_add]
  rw [scaled_hessian hJ,zoom_line,← hx,hessian_eq]
  apply two <;> simp [jet,mat,ha,hb]

theorem on_left (hJ : 0 < J) (hl : J*(u-c) ≤ -2*R) :
    LineData (scaled J c η) u (-3*((drop-η)/(3*J^2))) := by
  rw [show -3*((drop-η)/(3*J^2))=(J^2)⁻¹*(-drop+η) by ring]
  exact line_data hJ rfl (left_field hl)

theorem on_right (hJ : 0 < J) (hr : gate ≤ J*(u-c)) :
    LineData (scaled J c η) u (3*(η/(3*J^2))) := by
  rw [show 3*(η/(3*J^2))=(J^2)⁻¹*(0+η) by ring]
  exact line_data hJ rfl (right_field hr)

theorem LineData.force_eq (h : LineData f u g) (ρ t : ℝ)
    (he : ρ*|t| *t=g) :
    force (hessian f (u • axial)) ρ (u • axial-(u-t) • axial) = ∇ f (u • axial) := by
  rw [force,← sub_smul,sub_sub_cancel,map_smul,h.curvature,smul_zero,zero_add,
    norm_smul,norm_axial,mul_one,Real.norm_eq_abs,smul_smul,he,h.gradient]

theorem left_step {t : Trial} (h : LineData f u (-3*t.p))
    (hp : 0 ≤ t.p) :
    force (hessian f (u • axial)) 1 (u • axial-(u+t.d) • axial) = ∇ f (u • axial) := by
  rw [← sub_neg_eq_add]
  apply h.force_eq
  rw [abs_neg,abs_of_nonneg t.d_pos,one_mul,mul_neg,← sq,Trial.d,Real.sq_sqrt (by positivity)]
  ring

theorem right_step {t : Trial} (h : LineData f u (3*t.q))
    (hq : 0 ≤ t.q) :
    force (hessian f (u • axial)) 1 (u • axial-(u-t.e) • axial) = ∇ f (u • axial) := by
  apply h.force_eq
  rw [abs_of_nonneg t.e_pos,one_mul,← sq,Trial.e,Real.sq_sqrt (by positivity)]

theorem first_step {t : Trial} (h : LineData f 0 (-3*t.p)) (hp : 0 ≤ t.p) :
    force (hessian f 0) (1/2) (0-t.X 1 • axial) = ∇ f 0 := by
  have hh := h.force_eq (1/2) (-t.X 1) (by
    rw [abs_neg,t.X_one,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) t.d_pos)]
    have he := Real.sq_sqrt (by positivity : 0 ≤ 3*t.p)
    have hi := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    unfold Trial.d
    linear_combination -(√(3*t.p))^2/2 * hi - he)
  simpa only [zero_smul,sub_neg_eq_add,zero_add] using hh

theorem scalar_mix (k : ℕ) (x : ℝ) (hσ : 0 ≤ σ) :
    mix k (x • axial) (σ • axial) = blend k x (√σ) • axial := by
  have he : inverseRadial (σ • axial) = √σ • axial := by
    have ha : ‖√σ • axial‖ • (√σ • axial) = σ • axial := by
      rw [norm_smul,norm_axial,mul_one,Real.norm_of_nonneg (sqrt_nonneg _),smul_smul,
        ← sq,sq_sqrt hσ]
    rw [← ha,inverseRadial_radial]
  rw [mix,he,smul_smul,smul_smul,← add_smul,blend]
  congr 1
  ring

theorem unique_step (hf : f ∈ C22[1]) (hc : ConvexOn ℝ Set.univ f) (hρ : 0 < ρ)
    {y z w : Plane} (hz : force (hessian f y) ρ (y-z) = ∇ f y)
    (hw : force (hessian f y) ρ (y-w) = ∇ f y) : z=w := by
  have hp := (convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ
    hf.contDiff.contDiffOn).mp hc y (Set.mem_univ y)
  exact sub_right_injective ((force_injective hp hρ) (hz.trans hw.symm))

end Profile

end AcceleratedCubic.Excursion
