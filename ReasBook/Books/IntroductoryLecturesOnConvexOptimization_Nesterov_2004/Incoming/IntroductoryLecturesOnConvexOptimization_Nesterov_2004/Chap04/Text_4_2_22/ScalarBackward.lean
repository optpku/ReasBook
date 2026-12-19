/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.ScalarModel

/-! # Two consecutive errors bound the preceding error -/

noncomputable section

namespace AcceleratedCubic.Excursion.Legacy

open scoped Gradient DegreeConditioning FunctionClasses Topology
open Filter CubicComparison CubicConditioning HasLipschitzContinuousHessian
open HasUniformConvexityParameterOfDegree

variable {z : ℝ} {x S : ℕ → ℝ}

/-- A scalar cubic model step from y cannot cover more than half of the
remaining distance to z for the pure cubic. -/
theorem backward {ρ y t : ℝ} (hr : 0 < ρ)
    (h : force (hessian (objective 0 z) y) ρ (y-t) = ∇ (objective 0 z) y) :
    |y-z| ≤ 2 * |t-z| := by
  rw [force, second, grad, smul_eq_mul, Real.norm_eq_abs, zero_add, zero_add,
    ← add_mul] at h
  have hd : |y-t| ≤ |y-z| / 2 := by
    by_cases he : y-t = 0
    · rw [he, abs_zero]
      positivity
    have hp : 0 < |y-z| + ρ * |y-t| := by positivity
    have hh := congrArg abs h
    rw [abs_mul, abs_of_pos hp, abs_mul, abs_of_nonneg (by positivity : 0 ≤ |y-z| / 2)] at hh
    apply le_of_mul_le_mul_left _ hp
    linarith only [hh, show 0 ≤ ρ * |y-t| * |y-z| by positivity]
  have ht := abs_sub_le y t z
  linarith

theorem mix_backward (h : Orbit (objective 0 z) x S) (k : ℕ) (hk : 1 ≤ k) :
    |(k:ℝ) * (x k - z) + 3 * (inverseRadial (S k) - z)| ≤
      2 * (k+3 : ℝ) * |x (k+1)-z| := by
  have hu := backward zero_lt_one (h.next k hk)
  have hi : (k:ℝ) * (x k - z) + 3 * (inverseRadial (S k) - z) =
      (k+3 : ℝ) * (mix k (x k) (S k) - z) := by
    rw [mix, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [hi, abs_mul, abs_of_pos (by positivity : 0 < (k+3 : ℝ))]
  linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k+3 : ℝ))]

theorem drift (h : Orbit (objective 0 z) x S) (k : ℕ) (hk : 1 ≤ k) :
    |inverseRadial (S (k+1)) - inverseRadial (S k)| ≤
      ((k:ℝ)+2) * |x (k+1)-z| := by
  have ht := inverseRadial_error (S (k+1)) (S k)
  have he : S (k+1) - S k =
      -(weight k / 3 * (|x (k+1)-z| / 2 * (x (k+1)-z))) := by
    rw [h.update k hk, grad, zero_add, smul_eq_mul]
    ring
  have hw : 0 ≤ weight k / 3 := by unfold weight; positivity
  simp only [Real.norm_eq_abs, he, abs_neg, abs_mul, abs_of_nonneg hw,
    abs_of_nonneg (by positivity : 0 ≤ |x (k+1)-z| / 2)] at ht
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  refine ht.trans ?_
  rw [mul_pow]
  have hw' : weight k / 3 ≤ ((k:ℝ)+2)^2 := by
    unfold weight
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  linarith only [mul_le_mul_of_nonneg_right hw' (sq_nonneg |x (k+1)-z|)]

private theorem split (a b c d : ℝ) :
    |a| ≤ |a + 3*b| + 3 * |d-b| + |c + 3*d| + |c| := by
  have he : a = (a + 3*b) + 3*(d-b) - (c+3*d) + c := by ring
  calc
    |a| = |(a + 3*b) + 3*(d-b) - (c+3*d) + c| := congrArg abs he
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      simpa only [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3)] using
        abs_add_le (a+3*b) (3*(d-b))

/-- Consecutive small errors cannot both be arbitrarily smaller than the
previous one. This uses the dual update as well as both cubic steps. -/
theorem two_errors (h : Orbit (objective 0 z) x S) (k : ℕ) (hk : 1 ≤ k) :
    |x k-z| ≤ 19 * |x (k+1)-z| + 10 * |x (k+2)-z| := by
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have ht := split ((k:ℝ) * (x k-z)) (inverseRadial (S k)-z)
    (((k:ℝ)+1) * (x (k+1)-z)) (inverseRadial (S (k+1))-z)
  rw [sub_sub_sub_cancel_right, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
    abs_mul, abs_of_pos (by positivity : 0 < (k:ℝ)+1)] at ht
  have hu := mix_backward h (k+1) (by omega)
  rw [Nat.cast_succ] at hu
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) by linarith)
  linarith only [ht, mix_backward h k hk, hu, drift h k hk,
    mul_le_mul_of_nonneg_right hp (abs_nonneg (x (k+1)-z)),
    mul_le_mul_of_nonneg_right hp (abs_nonneg (x (k+2)-z))]

private theorem undo {e : ℕ → ℝ} (hn : ∀ i, 0 ≤ e i)
    (hb : ∀ i, 1 ≤ i → e i ≤ 19 * e (i+1) + 10 * e (i+2)) (N : ℕ)
    (ht : ∀ i, 1 ≤ i → N ≤ i → e i = 0) : e 1 = 0 := by
  induction N with
  | zero => exact ht 1 le_rfl (Nat.zero_le _)
  | succ N ih =>
    apply ih
    intro i hi he
    rcases he.eq_or_lt with h | h
    · subst i
      have hm := hb N hi
      rw [ht (N+1) (by omega) le_rfl, ht (N+2) (by omega) (by omega)] at hm
      linarith [hn N]
    exact ht i hi h

/-- This orbit cannot even have a quadratic tail beginning at a later index. -/
theorem no_quadratic (h : Orbit (objective 0 z) x S) (hz : z ≠ 0) (k : ℕ) :
    ¬ HasQuadraticConvergenceFrom x z k := by
  rintro ⟨c, hc, ht, hr⟩
  let e (j : ℕ) := |x j-z|
  have hn (i : ℕ) : 0 ≤ e i := abs_nonneg _
  have hlim : Tendsto (fun j => c * e j) atTop (𝓝 0) := by
    simpa [e] using ((ht.sub_const z).abs.const_mul c)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (show (0:ℝ) < 1/32 by norm_num)))
  have hd (j : ℕ) (hj : N+k ≤ j) : e (j+1) ≤ 1/32 * e j := by
    have hu := hr.bound (show k ≤ j by omega)
    simp only [Nat.sub_zero, Real.norm_eq_abs] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (hN j (by omega)).le (hn _))
  have hb (j : ℕ) (hj : 1 ≤ j) : e j ≤ 19 * e (j+1) + 10 * e (j+2) := two_errors h j hj
  have he : e 1 = 0 := by
    apply undo hn hb (N+k)
    intro i hi hge
    linarith only [hn i, hb i hi, hd i hge, hd (i+1) (by omega)]
  have hf := backward (by norm_num) h.first
  unfold e at he
  rw [he, zero_sub, abs_neg, mul_zero] at hf
  exact (abs_pos.mpr hz).not_ge hf

/-- The stronger bootstrap assumption would force the very tail ruled out above. -/
theorem no_bootstrap (h : Orbit (objective 0 z) x S) (hz : z ≠ 0) (k : ℕ) :
    ¬ ∃ c : ℝ, 0 < c ∧
      (∀ j : ℕ, ‖x (k + j + 1) - z‖ ≤ c * ‖x (k + j) - z‖ ^ 2) ∧
      c * ‖x k - z‖ ≤ (1/2:ℝ) := by
  rintro ⟨c, hc, hq, hi⟩
  apply no_quadratic h hz k
  apply hasQuadraticConvergenceFrom_of_tailSeq
  have ht := quadraticTailTendstoZero_of_scaled_lt_one
    (r := fun j => ‖x (k+j) - z‖) hc (fun _ => norm_nonneg _) (by
      intro j
      simpa only [Nat.add_assoc] using hq j)
    (by simp only [Nat.add_zero]; linarith)
  refine ⟨c, hc, tendsto_iff_norm_sub_tendsto_zero.mpr ht, le_rfl, ?_⟩
  intro j _
  simpa only [Nat.add_assoc, Nat.sub_zero, sq, mul_assoc] using hq j

end AcceleratedCubic.Excursion.Legacy
