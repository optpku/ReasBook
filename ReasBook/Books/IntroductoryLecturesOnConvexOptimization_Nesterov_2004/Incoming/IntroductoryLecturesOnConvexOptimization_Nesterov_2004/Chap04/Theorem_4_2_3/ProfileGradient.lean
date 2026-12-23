/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileRadial
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHessian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The explicit profile is twice continuously differentiable
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open scoped Gradient RealInnerProductSpace

def object (p : Plane) : ℝ := F (p 0) (p 1)
def jet (p : Plane) : Jet := field (p 0) (p 1)
def grad (p : Plane) : Plane := pair (jet p).gx (jet p).gy
def matrix (a' b' c' : ℝ) : Plane →L[ℝ] Plane :=
  (row a' b').smulRight (pair 1 0) + (row b' c').smulRight (pair 0 1)
def mat (p : Plane) := matrix (jet p).xx (jet p).xy (jet p).yy

@[simp] theorem matrix_first (a' b' c' : ℝ) (u : Plane) :
    matrix a' b' c' u 0 = a'*u 0+b'*u 1 := by simp [matrix]

@[simp] theorem matrix_second (a' b' c' : ℝ) (u : Plane) :
    matrix a' b' c' u 1 = b'*u 0+c'*u 1 := by simp [matrix]

theorem object_rate (p : Plane) :
    HasFDerivAt object (row (jet p).gx (jet p).gy) p := by
  have cq := deriv_first p (q_deriv _)
  have hd := deriv_second p (cube_deriv _)
  have hw := (deriv_first p (wide_deriv _)).mul (deriv_second p (smooth_deriv _))
  have ht := (deriv_first p (tiny_deriv _)).mul (deriv_second p (oscillation_deriv _))
  apply deriv_row (((((value_part p).add hd).add cq).add hw).add ht)
  intro u
  simp [jet,field]
  ring

theorem gx_rate (p : Plane) :
    HasFDerivAt (fun x => (jet x).gx) (row (jet p).xx (jet p).xy) p := by
  have cq := deriv_first p (dq_deriv _)
  have hw := (deriv_first p (dw_deriv _)).mul (deriv_second p (smooth_deriv _))
  have ht := (deriv_first p (dt_deriv _)).mul (deriv_second p (oscillation_deriv _))
  apply deriv_row ((((first_part p).add cq).add hw).add ht)
  intro u
  simp [jet,field]
  ring

theorem gy_rate (p : Plane) :
    HasFDerivAt (fun x => (jet x).gy) (row (jet p).xy (jet p).yy) p := by
  have hd := deriv_second p (vertical_deriv _)
  have hw := (deriv_first p (wide_deriv _)).mul (deriv_second p (ds_deriv _))
  have ht := (deriv_first p (tiny_deriv _)).mul (deriv_second p (do₁_deriv _))
  apply deriv_row ((((second_part p).add hd).add hw).add ht)
  intro u
  simp [jet,field]
  ring

theorem grad_rate (p : Plane) : HasFDerivAt grad (mat p) p := by
  have he : grad = fun x : Plane => (jet x).gx • pair 1 0 + (jet x).gy • pair 0 1 :=
    funext fun x => pair_sum _ _
  rw [he]
  exact ((gx_rate p).smul_const _).add ((gy_rate p).smul_const _)

theorem object_gradient (p : Plane) : HasGradientAt object (grad p) p := grad_row (object_rate p)

theorem gradient_eq : ∇ object = grad := funext fun p => (object_gradient p).gradient

theorem jet_rates (p q : Plane) :
    |(jet p).xx-(jet q).xx| ≤ 0.01*‖p-q‖ ∧
    |(jet p).xy-(jet q).xy| ≤ 0.01*‖p-q‖ ∧
    |(jet p).yy-(jet q).yy| ≤ 0.97*‖p-q‖ :=
  entries (coord_diff p q 0) (coord_diff p q 1) (by
    rw [← norm_radius,← norm_radius]
    exact abs_norm_sub_norm_le _ _)

theorem cont_entry {k : ℝ} (hk : 0 ≤ k) {f : Plane → ℝ}
    (hf : ∀ p q, |f p-f q| ≤ k*‖p-q‖) : Continuous f := by
  apply LipschitzWith.continuous (K:=⟨k,hk⟩)
  exact LipschitzWith.of_dist_le_mul (fun p q => by
    rw [Real.dist_eq,dist_eq_norm_sub]
    exact hf p q)

theorem cont_xx : Continuous (fun x => (jet x).xx) :=
  cont_entry (k:=0.01) (by norm_num) (fun x y => (jet_rates x y).1)
theorem cont_xy : Continuous (fun x => (jet x).xy) :=
  cont_entry (k:=0.01) (by norm_num) (fun x y => (jet_rates x y).2.1)
theorem cont_yy : Continuous (fun x => (jet x).yy) :=
  cont_entry (k:=0.97) (by norm_num) (fun x y => (jet_rates x y).2.2)

theorem regular : ContDiff ℝ 2 object := by
  have h₁ : ContDiff ℝ 1 (fun x => (jet x).gx) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun p => (gx_rate p).differentiableAt,?_⟩
    rw [show fderiv ℝ (fun x => (jet x).gx) = fun p => row (jet p).xx (jet p).xy from
      funext fun p => (gx_rate p).fderiv]
    exact (cont_xx.smul continuous_const).add (cont_xy.smul continuous_const)
  have h₂ : ContDiff ℝ 1 (fun x => (jet x).gy) := by
    refine contDiff_one_iff_fderiv.mpr ⟨fun p => (gy_rate p).differentiableAt,?_⟩
    rw [show fderiv ℝ (fun x => (jet x).gy) = fun p => row (jet p).xy (jet p).yy from
      funext fun p => (gy_rate p).fderiv]
    exact (cont_xy.smul continuous_const).add (cont_yy.smul continuous_const)
  apply (contDiff_succ_iff_fderiv (n:=1)).mpr
  refine ⟨fun p => (object_rate p).differentiableAt,by simp,?_⟩
  rw [show fderiv ℝ object = fun p => row (jet p).gx (jet p).gy from
    funext fun p => (object_rate p).fderiv]
  exact (h₁.smul contDiff_const).add (h₂.smul contDiff_const)

end Profile

end AcceleratedCubic.Excursion
