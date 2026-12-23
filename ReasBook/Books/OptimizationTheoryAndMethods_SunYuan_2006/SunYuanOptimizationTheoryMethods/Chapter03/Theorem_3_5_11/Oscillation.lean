/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A twice continuously differentiable profile on the real line

At t = 2^(-k), the value is a positive constant times t^6 and the
first and second derivatives both vanish. Between these points the
derivative has the sign of t. The bounds at the origin are proved
directly from the bounded trigonometric factors.
-/

noncomputable section

namespace SunYuan.ScaledWells

open Filter Topology

def ω : ℝ := 4 * Real.pi / Real.log 2

theorem frequency : 8 ≤ ω := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold ω
  rw [le_div_iff₀ hp]
  linarith [Real.two_le_pi, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem omega_pos : 0 < ω := by linarith [frequency]

def phase (t : ℝ) := ω * Real.log t
def coefficient (t : ℝ) := 36 + ω^2 - 36 * Real.cos (phase t) - 6 * ω * Real.sin (phase t)
def first (t : ℝ) := 6 * (36 + ω^2) * (1 - Real.cos (phase t))
def second (t : ℝ) := 6 * (36 + ω^2) * (5 * (1 - Real.cos (phase t)) + ω * Real.sin (phase t))

def profile (t : ℝ) := t ^ 6 * coefficient t
def G (t : ℝ) := t ^ 5 * first t
def H (t : ℝ) := t ^ 4 * second t

theorem coefficient_lower (t : ℝ) : 16 ≤ coefficient t := by
  unfold coefficient
  have hi := (abs_le.mp (Real.abs_sin_le_one (phase t))).2
  have hc := (abs_le.mp (Real.abs_cos_le_one (phase t))).2
  nlinarith [frequency, mul_le_mul_of_nonneg_left hi omega_pos.le]

theorem first_nonneg (t : ℝ) : 0 ≤ first t := by
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))

private theorem damped {u : ℝ → ℝ} {C : ℝ} (h : ∀ t, |u t| ≤ C) {n : ℕ} (hn : n ≠ 0) :
    Tendsto (fun t : ℝ => t ^ n * u t) (𝓝 0) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht : Tendsto (fun t : ℝ => |t ^ n| * C) (𝓝 0) (𝓝 0) := by
    simpa [zero_pow hn] using (((tendsto_id (x := 𝓝 (0:ℝ))).pow n).abs.mul_const C)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) ht
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (h t) (abs_nonneg _)

private theorem zero_deriv {u : ℝ → ℝ} {C : ℝ} (h : ∀ t, |u t| ≤ C) {n : ℕ} (hn : n ≠ 0) :
    HasDerivAt (fun t : ℝ => t ^ (n+1) * u t) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine Tendsto.congr' ?_ ((damped h hn).mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add, zero_pow (Nat.succ_ne_zero n), zero_mul, sub_zero, smul_eq_mul,
    pow_succ]
  field_simp

theorem deriv_profile (t : ℝ) : HasDerivAt profile (G t) t := by
  by_cases ht : t = 0
  · subst t
    have h (z : ℝ) : |coefficient z| ≤ 72 + ω^2 + 6*ω := by
      have hs := abs_le.mp (Real.abs_sin_le_one (phase z))
      have hc := abs_le.mp (Real.abs_cos_le_one (phase z))
      rw [abs_le]
      unfold coefficient
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hs.1 omega_pos.le,
        mul_le_mul_of_nonneg_left hs.2 omega_pos.le, omega_pos]
    rw [show G 0 = 0 by simp [G]]
    exact zero_deriv h (by decide : 5 ≠ 0)
  have hp : HasDerivAt phase (ω * t⁻¹) t := (Real.hasDerivAt_log ht).const_mul ω
  have hc := ((hp.cos.const_mul 36).const_sub (36+ω^2)).sub (hp.sin.const_mul (6*ω))
  have hh := ((hasDerivAt_id' t).pow 6).mul hc
  convert! hh using 1
  unfold G first
  simp only [Pi.pow_apply, Nat.cast_ofNat]
  norm_num
  field_simp
  ring

theorem deriv_G (t : ℝ) : HasDerivAt G (H t) t := by
  by_cases ht : t = 0
  · subst t
    have h (z : ℝ) : |first z| ≤ 12*(36+ω^2) := by
      rw [abs_of_nonneg (first_nonneg z)]
      unfold first
      have hm := sub_le_sub_left (Real.neg_one_le_cos (phase z)) 1
      linarith only [mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 36 + ω^2 by positivity)]
    rw [show H 0 = 0 by simp [H]]
    exact zero_deriv h (by decide : 4 ≠ 0)
  have hp : HasDerivAt phase (ω * t⁻¹) t := (Real.hasDerivAt_log ht).const_mul ω
  have hh := ((hasDerivAt_id' t).pow 5).mul
    ((hp.cos.const_sub 1).const_mul (6*(36+ω^2)))
  convert! hh using 1
  unfold H second
  norm_num
  field_simp

theorem continuous_H : Continuous H := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst t
    have h (z : ℝ) : |second z| ≤ 6*(36+ω^2)*(10+ω) := by
      unfold second
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 6*(36+ω^2))]
      refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (by positivity)
      have hs := abs_le.mp (Real.abs_sin_le_one (phase z))
      have hc := abs_le.mp (Real.abs_cos_le_one (phase z))
      constructor <;> linarith [mul_le_mul_of_nonneg_left hs.1 omega_pos.le,
        mul_le_mul_of_nonneg_left hs.2 omega_pos.le]
    rw [ContinuousAt, show H 0 = 0 by simp [H]]
    exact damped h (by decide : 4 ≠ 0)
  unfold H second phase
  fun_prop

theorem profile_smooth : ContDiff ℝ 2 profile := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (deriv_profile t).differentiableAt, by simp, ?_⟩
  rw [show deriv profile = G from funext fun t => (deriv_profile t).deriv,
    contDiff_one_iff_deriv]
  refine ⟨fun t => (deriv_G t).differentiableAt, ?_⟩
  rw [show deriv G = H from funext fun t => (deriv_G t).deriv]
  exact continuous_H

theorem at_power (k : ℕ) :
    let t := (1/2:ℝ)^k
    profile t = t^6*ω^2 ∧ G t = 0 ∧ H t = 0 := by
  have hp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have he : phase ((1/2:ℝ)^k) = -((k*2:ℕ) * (2 * Real.pi)) := by
    unfold phase ω
    rw [Real.log_pow, one_div, Real.log_inv]
    push_cast
    field_simp
    ring
  have hs : Real.sin ((k*2:ℕ) * (2 * Real.pi)) = 0 := by
    rw [show ((k*2:ℕ) : ℝ) * (2 * Real.pi) = ((k*4:ℕ):ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi _
  simp only [profile, coefficient, G, first, H, second, he, Real.sin_neg, Real.cos_neg,
    Real.cos_nat_mul_two_pi, hs]
  constructor
  · ring
  constructor <;> ring

end SunYuan.ScaledWells
