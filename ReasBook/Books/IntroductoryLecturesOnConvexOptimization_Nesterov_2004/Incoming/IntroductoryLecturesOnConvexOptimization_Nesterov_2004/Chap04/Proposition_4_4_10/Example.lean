/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10.Spline
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10.Run

/-!
# The accepted first step can leave the initial ball by an arbitrary factor

Use the unit vector along the first axis as the starting point. The
curvature of the tilted ridge vanishes there while its slope does not.
After the first step this ridge will be inactive.
-/

noncomputable section

namespace CubicRadius

open scoped Gradient
open Set

def axis : Plane := !₂[1, 0]
def tilted (b : ℝ) : Plane := !₂[1, b]
def landing (Y : ℝ) : Plane := !₂[7/16, -Y]

@[simp] theorem axis₀ : axis 0 = 1 := rfl
@[simp] theorem axis₁ : axis 1 = 0 := rfl
@[simp] theorem tilted₀ (b : ℝ) : tilted b 0 = 1 := rfl
@[simp] theorem tilted₁ (b : ℝ) : tilted b 1 = b := rfl
@[simp] theorem landing₀ (Y : ℝ) : landing Y 0 = 7/16 := rfl
@[simp] theorem landing₁ (Y : ℝ) : landing Y 1 = -Y := rfl

theorem dot (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem norm_pair (u : Plane) : ‖u‖^2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot, sq, sq]

@[simp] theorem norm_axis : ‖axis‖ = 1 := by
  nlinarith [norm_nonneg axis, show ‖axis‖^2 = 1 by simp [norm_pair]]

@[simp] theorem ax (v : Plane) : inner ℝ axis v = v 0 := by simp [dot]
@[simp] theorem ti (b : ℝ) (v : Plane) : inner ℝ (tilted b) v = v 0 + b * v 1 := by simp [dot]

def cost (A B b : ℝ) := objective A B axis (tilted b)

def initialM (Y : ℝ) : ℝ := 2 / ‖landing Y - axis‖

variable {A B b Y : ℝ}

theorem initialM_spec (hy : 1 ≤ Y) :
    initialM Y ∈ Ioc (0:ℝ) (40000 * Y^2) ∧
      initialM Y / 2 * ‖landing Y - axis‖ = 1 := by
  have he : 1 ≤ ‖landing Y - axis‖ :=
    le_trans (by simpa [Real.norm_eq_abs, abs_of_pos (show 0 < Y by linarith)] using hy)
      (PiLp.norm_apply_le (landing Y - axis) 1)
  have hp : 0 < ‖landing Y - axis‖ := by linarith
  unfold initialM
  refine ⟨⟨by positivity, (div_le_iff₀ hp).mpr ?_⟩, by field_simp⟩
  have hs : 1 ≤ Y^2 := by nlinarith
  linarith [mul_le_mul hs he (by norm_num) (sq_nonneg Y)]

theorem start_grad (A B b : ℝ) (hb : B * b = 16 / 3 * Y) :
    (∇ (cost A B b) axis) 0 = 1 + 3 * A + 3/8 * B ∧
    (∇ (cost A B b) axis) 1 = 2 * Y := by
  unfold cost
  norm_num [grad_obj, diff, slope]
  constructor <;> linarith only [hb]

theorem start_hess (A B b : ℝ) (v : Plane) :
    hessian (cost A B b) axis v = v + (A * 6 * v 0) • axis := by
  unfold cost
  norm_num [hess_obj, diff, bend]

theorem landing_stationary (hy : 1 ≤ Y)
    (hB : B = A + 1/3) (hb : B * b = 16 / 3 * Y) :
    ∇ (cost A B b) axis + hessian (cost A B b) axis (landing Y - axis) =
      -((initialM Y / 2 * ‖landing Y - axis‖) • (landing Y - axis)) := by
  rw [(initialM_spec hy).2, one_smul, start_hess]
  obtain ⟨hx, hv⟩ := start_grad A B b hb
  ext i
  fin_cases i <;> norm_num [hx, hv] <;> linarith

theorem landing_cost (A B : ℝ) (hy : 1 ≤ Y) (h : 0 ≤ b) :
    cost A B b (landing Y) = ((7/16)^2 + Y^2) / 2 + A * (7/16)^3 := by
  have ht : b * (-Y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h (by linarith)
  unfold cost objective
  simp only [norm_pair, landing₀, landing₁, ax, ti, ramp, diff, even_two.neg_pow]
  rw [max_eq_right (by linarith : 7/16 + b * -Y - 1/2 ≤ 0),
      max_eq_right (by linarith : 7/16 + b * -Y - 3/4 ≤ 0),
      max_eq_right (by linarith : 7/16 + b * -Y - 1 ≤ 0)]
  norm_num

theorem start_cost (A B b : ℝ) :
    cost A B b axis = 1/2 + A + 3/32 * B := by
  unfold cost objective
  norm_num [diff, ramp]
  ring

theorem landing_accepted (hy : 1 ≤ Y) (hA : A = 100 * Y^2)
    (hB : B = A + 1/3) (hb : B * b = 16 / 3 * Y) (h : 0 ≤ b) :
    cost A B b (landing Y) ≤ cubicRegularizationQuadraticApproximation
      (cost A B b) (initialM Y) axis (landing Y) := by
  unfold cubicRegularizationQuadraticApproximation
  have hp := (initialM_spec hy).1.1
  apply le_add_of_le_of_nonneg _ (by positivity)
  rw [landing_cost A B hy h, secondOrderTaylorModelAt_apply, start_hess, start_cost]
  obtain ⟨hx, hv⟩ := start_grad A B b hb
  simp only [dot, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    hx, hv, landing₀, landing₁, axis₀, axis₁]
  linarith only [show 1 ≤ Y^2 by nlinarith, hA, hB]

end CubicRadius
