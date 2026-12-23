/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfilePrepared
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionEstimates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integer times on the two distinct scales
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

def scale : ℝ := √(2*drop/81)
def size (n : ℕ) := (n:ℝ)+2
def K (n : ℕ) := (n+2)^2
def J (n : ℕ) : ℝ := ↑⌈scale*size n^3⌉₊
def M (n : ℕ) : ℕ := 3*⌈scale*size n^3⌉₊

theorem drop_pos : 0 < drop := by linarith only [drop_bounds.1]
theorem scale_sq : scale^2 = 2*drop/81 :=
  Real.sq_sqrt (by have := drop_pos; positivity)

theorem scale_gt : 1 < scale := by
  have hs : 0 ≤ scale := Real.sqrt_nonneg _
  nlinarith only [hs,scale_sq,drop_bounds.1]

theorem scale_pos : 0 < scale := lt_trans zero_lt_one scale_gt

variable (n : ℕ)

theorem size_pos : 0 < size n := by unfold size; positivity

theorem K_eq : (K n:ℝ) = size n^2 := by unfold K size; push_cast; rfl

theorem M_eq : (M n:ℝ) = 3*J n := by unfold M J; push_cast; rfl

theorem wide_time : size n^3 ≤ J n :=
  (le_mul_of_one_le_left (pow_nonneg (size_pos n).le _) scale_gt.le).trans (Nat.le_ceil _)

theorem J_pos : 0 < J n := (pow_pos (size_pos n) _).trans_le (wide_time n)

theorem K_gt : 1 < K n := by
  have h : (1:ℝ) < K n := by
    rw [K_eq,size]
    nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  exact_mod_cast h

theorem K_M : K n < M n := by
  have h : (K n:ℝ) < M n := by
    rw [K_eq,M_eq]
    have h₁ : size n^2 ≤ size n^3 := by
      apply pow_le_pow_right₀ _ (by norm_num)
      unfold size
      linarith only [Nat.cast_nonneg (α:=ℝ) n]
    linarith only [h₁,wide_time n,J_pos n]
  exact_mod_cast h

theorem K_pos : 1 ≤ K n := (K_gt n).le
theorem M_pos : 1 ≤ M n := (K_pos n).trans (K_M n).le

theorem K_mass : 1 < mass (K n) := by simpa using mass_mono (K_gt n)
theorem M_mass : 1 < mass (M n) := (K_mass n).trans (mass_mono (K_M n))

theorem size_inv : Tendsto (fun n => (size n)⁻¹) atTop (𝓝 0) := by
  have hh : Tendsto (fun n => size n) atTop atTop := by
    simpa [size,Function.comp_def] using
      (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 2)
  exact hh.inv_tendsto_atTop

theorem size_power {i : ℕ} (hi : i ≠ 0) :
    Tendsto (fun n => (size n^i)⁻¹) atTop (𝓝 0) := by
  simpa [inv_pow,hi] using size_inv.pow i

def gamma (n : ℕ) := J n/size n^3

theorem gamma_limit : Tendsto gamma atTop (𝓝 scale) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (g:=fun _ => scale) (h:=fun n => scale+(size n^3)⁻¹)
    (by simpa using (size_power (by decide : 3 ≠ 0)).const_add scale) ?_ ?_
  · intro n
    exact (le_div_iff₀ (pow_pos (size_pos n) 3)).mpr (Nat.le_ceil _)
  intro n
  have hh := size_pos n
  rw [gamma,div_le_iff₀ (by positivity),add_mul,inv_mul_cancel₀ (by positivity)]
  exact (Nat.ceil_lt_add_one (mul_nonneg scale_pos.le (pow_nonneg hh.le _))).le

theorem over_J : Tendsto (fun n => size n^3 / J n) atTop (𝓝 scale⁻¹) := by
  simpa [gamma,Pi.inv_def] using gamma_limit.inv₀ scale_pos.ne'

theorem J_inv : Tendsto (fun n => (J n)⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero _ _ (size_power (by decide : 3 ≠ 0))
  · intro n
    exact (inv_pos.mpr (J_pos n)).le
  intro n
  simpa only [one_div] using one_div_le_one_div_of_le (pow_pos (size_pos n) 3) (wide_time n)

theorem small_ratio : Tendsto (fun n => size n^2 / J n) atTop (𝓝 0) := by
  have he := over_J.mul size_inv
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with n
  have := size_pos n
  have := J_pos n
  field_simp

theorem tiny_ratio : Tendsto (fun n => size n / J n) atTop (𝓝 0) := by
  have he := small_ratio.mul size_inv
  rw [mul_zero] at he
  apply he.congr'
  filter_upwards with n
  have := size_pos n
  have := J_pos n
  field_simp

end History

end Profile

end AcceleratedCubic.Excursion
