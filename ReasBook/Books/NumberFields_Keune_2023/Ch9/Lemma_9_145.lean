/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Theorem_8_39
public import Mathlib.Analysis.Complex.AbelLimit
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open Real Filter Finset Asymptotics
open scoped Topology Asymptotics

public theorem tendsto_sum_exp_mul_I_div_natCast (ϑ : ℝ) (h0 : 0 < ϑ) (h2π : ϑ < 2 * π) :
    Filter.Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.Icc 1 M, Complex.exp (k * ϑ * Complex.I) / k)
      Filter.atTop (nhds ((-Real.log (2 * Real.sin (ϑ / 2)) : ℂ) +
        Complex.I * (π / 2 - ϑ / 2))) := by
  let z : ℂ := Complex.exp ((ϑ : ℂ) * Complex.I)
  have hz_norm : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I ϑ
  have hz_ne : z ≠ 1 := by
    intro hz
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hz
    have him : ϑ = (k : ℝ) * (2 * Real.pi) := by
      simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
    have hπ : 0 < 2 * Real.pi := by positivity
    have hkpos : 0 < (k : ℝ) := (mul_pos_iff_of_pos_right hπ).mp (him ▸ h0)
    have hklt : (k : ℝ) < 1 := (mul_lt_mul_iff_of_pos_right hπ).mp (by rw [← him, one_mul]; exact h2π)
    have : (0 : ℤ) < k := by exact_mod_cast hkpos
    have : k < (1 : ℤ) := by exact_mod_cast hklt
    omega
  have hgeom (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, z ^ k) = z * ∑ k ∈ Finset.range n, z ^ k := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hh, Finset.sum_insert (by simp), ih, Finset.sum_range_succ, mul_add, pow_succ']
      ac_rfl
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, z ^ k) =O[atTop] (fun n : ℕ => (n : ℝ) ^ (0 : ℝ)) := by
    refine IsBigO.of_bound (2 / ‖z - 1‖) (Eventually.of_forall fun n => ?_)
    rw [hgeom, geom_sum_eq hz_ne, norm_mul, hz_norm, one_mul, norm_div, Real.rpow_zero,
      norm_one, mul_one]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖z ^ n - 1‖ ≤ ‖z ^ n‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow, hz_norm, one_add_one_eq_two]
  obtain ⟨l, hl⟩ := NumberTheory.LSeries.converges_of_sum_isBigO (fun n => z ^ n)
    (le_rfl : (0 : ℝ) ≤ 0) hO (s := (1 : ℂ)) (by simp)
  change Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, _root_.LSeries.term (fun k => z ^ k) 1 k)
    atTop (𝓝 l) at hl
  have hcs (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, _root_.LSeries.term (fun k => z ^ k) 1 k) =
      ∑ k ∈ Finset.Icc 1 n, z ^ k / (k : ℂ) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [_root_.LSeries.term_of_ne_zero (by have := (Finset.mem_Icc.mp hk).1; omega),
      Complex.cpow_one]
  have hIcc : Tendsto (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, z ^ k / (k : ℂ)) atTop (𝓝 l) :=
    hl.congr hcs
  have hRange : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, z ^ k / (k : ℂ)) atTop (𝓝 l) := by
    apply (tendsto_add_atTop_iff_nat 1).mp
    refine hIcc.congr fun n => ?_
    rw [Nat.range_succ_eq_Icc_zero, Finset.Icc_eq_cons_Ioc (Nat.zero_le n),
      Finset.sum_cons, ← Finset.Icc_add_one_left_eq_Ioc]
    simp
  have hr_map : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[<] (1 : ℝ))
      ((𝓝[<] (1 : ℝ)).map Complex.ofReal) := tendsto_map
  have hab := (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt hRange).comp hr_map
  have hAbel : Tendsto (fun r : ℝ => -Complex.log (1 - z * (r : ℂ))) (𝓝[<] 1) (𝓝 l) := by
    refine hab.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)),
      (self_mem_nhdsWithin : Set.Iio (1 : ℝ) ∈ 𝓝[<] 1)] with r hr0 hr1
    have hzr : ‖z * (r : ℂ)‖ < 1 := by simpa [norm_mul, hz_norm, abs_of_pos hr0] using hr1
    have ht := (Complex.hasSum_taylorSeries_neg_log hzr).tsum_eq
    change (∑' k : ℕ, z ^ k / (k : ℂ) * (r : ℂ) ^ k) = _
    rw [← ht]
    apply tsum_congr
    intro k
    rw [mul_pow, div_eq_mul_inv, div_eq_mul_inv]
    ring
  let t : ℝ := ϑ / 2
  let r : ℝ := 2 * Real.sin t
  let w : ℂ := (Real.log r : ℂ) + ((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I
  have ht0 : 0 < t := by dsimp [t]; linarith
  have htp : t < Real.pi := by dsimp [t]; linarith
  have hr : 0 < r := mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi ht0 htp)
  have hw_im : w.im = t - Real.pi / 2 := by simp [w, Complex.mul_im]
  have hExp : Complex.exp w = 1 - z := by
    have hdouble : z = Complex.exp ((t : ℂ) * Complex.I) ^ 2 := by
      rw [sq, ← Complex.exp_add]
      unfold z t
      congr 1
      push_cast
      ring
    have hinv : Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, show -(t : ℂ) * Complex.I + (t : ℂ) * Complex.I = 0 by ring,
        Complex.exp_zero]
    have hphase : Complex.exp (((t - Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((t : ℂ) * Complex.I) * (-Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, div_eq_mul_inv, Complex.inv_I]
    change Complex.exp ((Real.log r : ℂ) + ((t - π / 2 : ℝ) : ℂ) * Complex.I) = _
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr, hphase, hdouble]
    simp only [r, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin]
    calc
      _ = (Complex.exp (-(t : ℂ) * Complex.I) * Complex.exp ((t : ℂ) * Complex.I) -
          Complex.exp ((t : ℂ) * Complex.I) ^ 2) * (-(Complex.I * Complex.I)) := by ring
      _ = _ := by rw [Complex.I_mul_I, neg_neg, mul_one, hinv]
  have hlog : Complex.log (1 - z) = w := by
    rw [← hExp]
    exact Complex.log_exp (by rw [hw_im]; linarith [Real.pi_pos])
      (by rw [hw_im]; linarith [Real.pi_pos])
  have hz_mem : 1 - z ∈ Complex.slitPlane := by
    have hmod : toIocMod Real.two_pi_pos (-Real.pi) w.im = w.im := by
      apply (toIocMod_eq_self Real.two_pi_pos).mpr
      rw [Set.mem_Ioc, hw_im]
      constructor <;> linarith [Real.pi_pos]
    rw [← hExp, Complex.exp_mem_slitPlane, hmod, hw_im]
    linarith [Real.pi_pos]
  have hcont : Continuous (fun r : ℝ => (1 : ℂ) - z * (r : ℂ)) :=
    continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)
  have hlogLimit : Tendsto (fun r : ℝ => -Complex.log (1 - z * (r : ℂ))) (𝓝[<] 1)
      (𝓝 (-Complex.log (1 - z))) := by
    have harg : Tendsto (fun r : ℝ => (1 : ℂ) - z * (r : ℂ)) (𝓝[<] 1) (𝓝 (1 - z)) := by
      simpa using hcont.continuousAt.tendsto.mono_left (show 𝓝[<] (1 : ℝ) ≤ 𝓝 1 from nhdsWithin_le_nhds)
    exact (harg.clog hz_mem).neg
  have hl_eq : l = -w := by rw [← hlog]; exact tendsto_nhds_unique hAbel hlogLimit
  have htarget : -w =
      (-Real.log (2 * Real.sin (ϑ / 2)) : ℂ) + Complex.I * (π / 2 - ϑ / 2) := by
    simp only [w, r, t, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [hl_eq, htarget] at hIcc
  refine hIcc.congr fun n => ?_
  apply Finset.sum_congr rfl
  intro k _
  unfold z
  rw [show (k : ℂ) * (ϑ : ℂ) * Complex.I = (k : ℂ) * ((ϑ : ℂ) * Complex.I) by ring, Complex.exp_nat_mul]
