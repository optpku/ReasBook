/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileRun
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The rescaled objective and its differential data
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace

@[simp] theorem norm_axial : ‖axial‖ = 1 := by
  simp [norm_radius,radius]

def zoom (J c : ℝ) (x : Plane) : Plane := J • (x - c • axial)

def tilt (η : ℝ) (p : Plane) : ℝ := object p + η*p 0

def scaled (J c η : ℝ) (x : Plane) : ℝ := (J^3)⁻¹*tilt η (zoom J c x)

variable {J c η : ℝ}

theorem zoom_diff (J c : ℝ) (x : Plane) :
    HasFDerivAt (zoom J c) (J • ContinuousLinearMap.id ℝ Plane) x :=
  ((hasFDerivAt_id (𝕜:=ℝ) x).sub_const (c • axial)).const_smul J

theorem zoom_sub (J c : ℝ) (x y : Plane) : zoom J c x - zoom J c y = J • (x-y) := by
  simp [zoom,← smul_sub]

theorem zoom_line (J c t : ℝ) : zoom J c (t • axial) = (J*(t-c)) • axial := by
  rw [zoom,← sub_smul,smul_smul]

theorem scaled_regular (J c η : ℝ) : ContDiff ℝ 2 (scaled J c η) := by
  have hz : ContDiff ℝ 2 (zoom J c) :=
    (contDiff_const (c:=J)).smul (contDiff_id.sub (contDiff_const (c:=c • axial)))
  exact (contDiff_const (c:=(J^3)⁻¹)).mul ((regular.add
    ((contDiff_const (c:=η)).mul (atCoord 0).contDiff)).comp hz)

theorem scaled_grad (hJ : 0 < J) :
    ∇ (scaled J c η) = fun x => (J^2)⁻¹ • (grad (zoom J c x) + η • axial) := by
  funext x
  have h := (((object_rate (zoom J c x)).add
    ((deriv_coord (zoom J c x) 0).const_mul η)).comp x
      (zoom_diff J c x)).const_mul (J^3)⁻¹
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert h using 1
  all_goals try rfl
  apply ContinuousLinearMap.ext
  intro u
  rw [InnerProductSpace.toDual_apply_apply,inner_eq]
  simp [grad]
  field_simp
  ring

theorem scaled_hessian (hJ : 0 < J) (x : Plane) :
    hessian (scaled J c η) x = J⁻¹ • hessian object (zoom J c x) := by
  rw [hessian_def,scaled_grad hJ,hessian_eq]
  have h := (((grad_rate (zoom J c x)).comp x (zoom_diff J c x)).add_const
    (η • axial)).const_smul (J^2)⁻¹
  refine h.fderiv.trans ?_
  apply ContinuousLinearMap.ext
  intro u
  simp only [smul_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply,map_smul,smul_smul]
  rw [show (J^2)⁻¹ * J = J⁻¹ by field_simp]

theorem scaled_convex (hJ : 0 < J) : ConvexOn ℝ Set.univ (scaled J c η) := by
  apply (convexOn_iff_hessian_quadratic_form_nonneg isOpen_univ convex_univ
    (scaled_regular J c η).contDiffOn).mpr
  intro p _ u
  rw [scaled_hessian hJ,smul_apply,real_inner_smul_left]
  exact mul_nonneg (by positivity) ((convexOn_iff_hessian_quadratic_form_nonneg
    isOpen_univ convex_univ regular.contDiffOn).mp convex _ (Set.mem_univ _) u)

theorem scaled_unit (hJ : 0 < J) : scaled J c η ∈ C22[1] := by
  apply HasLipschitzContinuousHessian.of_contDiff_two_of_hessian_quadratic_sub_le
    (scaled_regular J c η)
  intro p q u
  rw [scaled_hessian hJ,scaled_hessian hJ,← smul_sub,smul_apply,
    real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hJ),NNReal.coe_one,one_mul]
  refine (mul_le_mul_of_nonneg_left (norm_bound _ _ _) (by positivity : 0 ≤ J⁻¹)).trans ?_
  rw [zoom_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hJ]
  field_simp
  exact le_rfl

end Profile

end AcceleratedCubic.Excursion
