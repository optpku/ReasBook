/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/


import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Proposition_4_4_10.Example

/-!
# Return time after the first accepted step

Once the second ridge is inactive it stays inactive. The flat
coordinate then solves a scalar equation involving the norm of the
full step. That norm bounds the change in this coordinate from above.
-/

noncomputable section

namespace CubicRadius

open scoped Gradient
open Set

variable {A B b Y T : ℝ} {x z : Plane}

theorem inactive (hb : 0 ≤ b) (hx : x 0 ∈ Icc (0:ℝ) (1/2)) (hv : x 1 ≤ 0) :
    diff slope (inner ℝ (tilted b) x) = 0 ∧ diff bend (inner ℝ (tilted b) x) = 0 := by
  have h : 0 ≥ b * x 1 := mul_nonpos_of_nonneg_of_nonpos hb hv
  have ht : inner ℝ (tilted b) x ≤ 1/2 := by rw [ti]; linarith [hx.2]
  generalize inner ℝ (tilted b) x = u at *
  unfold diff slope bend
  rw [max_eq_right (show u-1/2 ≤ 0 by linarith),
    max_eq_right (show u-3/4 ≤ 0 by linarith), max_eq_right (show u-1 ≤ 0 by linarith)]
  norm_num

theorem equations {p : ℝ} (hb : 0 ≤ b) (hx : x 0 ∈ Icc (0:ℝ) (1/2)) (hv : x 1 ≤ 0)
    (he : ∇ (cost A B b) x + hessian (cost A B b) x (z-x) = -(p • (z-x))) :
    (1 + 6 * A * x 0 + p) * z 0 = 3 * A * (x 0)^2 + p * x 0 ∧
      z 1 = -p * (z 1 - x 1) := by
  obtain ⟨h₁,h₂⟩ := inactive hb hx hv
  unfold cost at he
  rw [grad_obj, hess_obj, h₁, h₂] at he
  simp only [ax, slope, bend, max_eq_left hx.1, mul_zero, zero_mul, zero_smul, add_zero] at he
  have he₀ := congrArg (fun w : Plane => w 0) he
  have he₁ := congrArg (fun w : Plane => w 1) he
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    axis₀, axis₁] at he₀ he₁
  constructor <;> linarith only [he₀,he₁]

private theorem first_coord {p a c : ℝ} (hA : 0 ≤ A) (hp : 0 ≤ p)
    (ha : a ∈ Icc (0:ℝ) (1/2))
    (he : (1 + 6 * A * a + p) * c = 3 * A * a^2 + p * a) :
    c ∈ Icc (0:ℝ) (1/2) := by
  have hh := ha.1
  have hpos : 0 < 1 + 6 * A * a + p := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ hpos).mp
    rw [mul_zero, he]
    positivity
  · apply le_trans _ ha.2
    apply (mul_le_mul_iff_right₀ hpos).mp
    rw [he]
    linarith only [show 0 ≤ 3 * A * a^2 by positivity, hh]

private theorem second_coord {p c d : ℝ} (hp : 0 ≤ p) (hc : c ≤ 0)
    (he : d = -p * (d - c)) : c ≤ d ∧ d ≤ 0 := by
  have h : 0 < 1 + p := by positivity
  constructor
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith only [he, hc]
  · apply (mul_le_mul_iff_right₀ h).mp
    linarith only [he, mul_nonpos_of_nonneg_of_nonpos hp hc]

private theorem movement {d : ℝ} (ht : 0 < T) (hY : Y = T^2)
    (h : 20000 * Y ^ 2 * d ^ 2 ≤ Y) :
    d ≤ 1 / (100 * T) := by
  apply (le_div_iff₀ (by positivity : 0 < 100 * T)).mpr
  apply le_of_sq_le_sq _ (by norm_num)
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * T^2 by positivity)).mp
  rw [hY] at h
  linarith only [h, sq_nonneg T]

theorem slow_step (ht : 0 < T) (hY : Y = T^2) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hx : x 0 ∈ Icc (0:ℝ) (1/2)) (hv : x 1 ∈ Icc (-Y) 0)
    (he : ∇ (cost A B b) x + hessian (cost A B b) x (z-x) =
      -((40000 * Y^2 / 2 * ‖z-x‖) • (z-x))) :
    z 0 ∈ Icc (0:ℝ) (1/2) ∧ z 1 ∈ Icc (-Y) 0 ∧ z 1 - x 1 ≤ 1 / (100 * T) := by
  obtain ⟨h₁,h₂⟩ := equations hb hx hv.2 he
  obtain ⟨hl,hu⟩ := second_coord (by positivity) hv.2 h₂
  refine ⟨first_coord hA (by positivity) hx h₁, ⟨hv.1.trans hl, hu⟩, ?_⟩
  have hn : z 1 - x 1 ≤ ‖z-x‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z-x) 1)
  apply movement ht hY
  have hh := mul_le_mul_of_nonneg_left hn
    (show 0 ≤ Y^2 * (z 1 - x 1) from mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hl))
  linarith only [h₂, hh, hv.1, hl]

variable {L : NNReal} {s : ℝ → Plane → Plane} {M : ℝ}

theorem trajectory (ht : 0 < T) (hY : Y = T^2) (hA : 0 ≤ A) (hb : 0 ≤ b)
    (hL : (L : ℝ) = 40000 * Y^2) (hf : cost A B b ∈ C22[L])
    (m : CubicRegularizationMethod (cost A B b) s M L axis) (h₁ : m 1 = landing Y)
    (hr : ∀ k : ℕ, m.regularization (k+1) = L) (k : ℕ) :
    m (k+1) 0 ∈ Icc (0:ℝ) (1/2) ∧ m (k+1) 1 ∈ Icc (-Y) 0 ∧
      m (k+1) 1 ≤ -Y + (k : ℝ) / (100 * T) := by
  induction k with
  | zero =>
    have hn : 0 ≤ Y := hY.symm ▸ sq_nonneg _
    rw [zero_add, h₁, landing₀, landing₁]
    norm_num [hn]
  | succ k ih =>
    have he := linearized_gradient_eq_neg_cubic_penalty_of_isMinOn
      (hf.toHessianLipschitzOn isOpen_univ convex_univ) (m.step_isMinOn (k+1))
    rw [← m.x_succ, (hr k).trans hL] at he
    obtain ⟨h₀,hv,hd⟩ := slow_step ht hY hA hb ih.1 ih.2.1 he
    refine ⟨h₀,hv,?_⟩
    push_cast
    rw [add_div]
    linarith only [hd, ih.2.2]

end CubicRadius
