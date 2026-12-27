/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-! # Proposition 9.46 · Keune, *Number Fields* -/

open Filter

open scoped Topology

@[expose] public section

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

private noncomputable def dcA (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, χ ((k : ZMod N) + 1)

private theorem dcA_succ (χ : DirichletCharacter ℂ N) (n : ℕ) :
    dcA χ (n + 1) = dcA χ n + χ ((n : ZMod N) + 1) := by
  unfold dcA
  rw [Finset.sum_range_succ]

private theorem dcA_zero_period {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    dcA χ N = 0 := by
  unfold dcA
  calc
    _ = ∑ a : ZMod N, χ (a + 1) := by
      refine Finset.sum_bij (fun k _ ↦ (k : ZMod N)) (fun k _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro i hi j hj hij
        have he := congrArg (fun a : ZMod N ↦ a.val) hij
        simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp hi),
          ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)] using he
      · intro a _
        exact ⟨a.val, Finset.mem_range.mpr a.val_lt, ZMod.natCast_zmod_val a⟩
      · intro k _
        rfl
    _ = ∑ a : ZMod N, χ a := by
      exact Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) (fun a ↦ χ a)
    _ = 0 := χ.sum_eq_zero_of_ne_one hχ

private theorem dcA_period {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    dcA χ (N + n) = dcA χ n := by
  have hzero := dcA_zero_period hχ
  unfold dcA at hzero ⊢
  rw [Finset.sum_range_add, hzero, zero_add]
  simp

private theorem dcA_bounded {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖dcA χ n‖ ≤ C := by
  refine ⟨∑ k ∈ Finset.range N, ‖dcA χ k‖,
    Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _), ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N
    · exact Finset.single_le_sum (f := fun k ↦ ‖dcA χ k‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)
    · have hN : 0 < N := NeZero.pos N
      have he : N + (n - N) = n := Nat.add_sub_of_le (le_of_not_gt hn)
      rw [← he, dcA_period hχ]
      exact ih (n - N) (by omega)

private noncomputable def dcP (n : ℕ) (s : ℂ) : ℂ :=
  (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)

private theorem dcP_norm (n : ℕ) (s : ℂ) :
    ‖dcP n s‖ = ((n : ℝ) + 1) ^ (-s.re) := by
  have hx : 0 < (n : ℝ) + 1 := by positivity
  rw [dcP, Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.neg_re]

private theorem dcP_diff (n : ℕ) : Differentiable ℂ (dcP n) := by
  have hn : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  unfold dcP
  simp only [Complex.cpow_def_of_ne_zero hn]
  exact ((differentiable_const _).mul differentiable_id.neg).cexp

private theorem dc_gap_real (s : ℂ) (hs : 0 < s.re) (x : ℝ) (hx : 0 < x) :
    ‖(x : ℂ) ^ (-s) - ((x + 1 : ℝ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * x ^ (-s.re - 1) := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ (-s)
  let g : ℝ → ℂ := fun t ↦ (-s) * (t : ℂ) ^ (-s - 1)
  have hd : ∀ t ∈ Set.Icc x (x + 1),
      HasDerivWithinAt f (g t) (Set.Icc x (x + 1)) t := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    have hn : -s ≠ 0 := neg_ne_zero.mpr (Complex.ne_zero_of_re_pos hs)
    exact (hasDerivAt_ofReal_cpow_const ht0.ne' hn).hasDerivWithinAt
  have hb : ∀ t ∈ Set.Icc x (x + 1), ‖g t‖ ≤ ‖s‖ * x ^ (-s.re - 1) := by
    intro t ht
    have ht0 : 0 < t := hx.trans_le ht.1
    unfold g
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
      Complex.sub_re, Complex.neg_re, Complex.one_re]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx ht.1 (by linarith)) (norm_nonneg _)
  have hx1 : x ≤ x + 1 := by linarith
  have h := (convex_Icc x (x + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hb (Set.left_mem_Icc.mpr hx1) (Set.right_mem_Icc.mpr hx1)
  rw [norm_sub_rev]
  simpa [f] using h

private theorem dcP_gap (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖dcP n s - dcP (n + 1) s‖ ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  simpa only [dcP, Nat.cast_add, Nat.cast_one] using
    dc_gap_real s hs ((n : ℝ) + 1) (by positivity)

private theorem dc_power_summable {p : ℝ} (hp : p < -1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ p) := by
  have h : Summable (fun n : ℕ ↦ (n : ℝ) ^ p) :=
    Real.summable_nat_rpow.mpr hp
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

private noncomputable def dcD (χ : DirichletCharacter ℂ N) (n : ℕ) (s : ℂ) : ℂ :=
  dcA χ (n + 1) * (dcP n s - dcP (n + 1) s)

private theorem dcD_diff (χ : DirichletCharacter ℂ N) (n : ℕ) :
    Differentiable ℂ (dcD χ n) := by
  unfold dcD
  exact (differentiable_const _).mul ((dcP_diff n).sub (dcP_diff (n + 1)))

private theorem dcD_sum_diff (χ : DirichletCharacter ℂ N) (t : Finset ℕ) :
    Differentiable ℂ (fun s ↦ ∑ n ∈ t, dcD χ n s) := by
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply differentiable_const
  | @insert n t hn ih =>
    simp only [Finset.sum_insert hn]
    exact (dcD_diff χ n).add ih

private theorem dcD_local {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (s : ℂ) (hs : 0 < s.re) :
    AnalyticAt ℂ (fun z ↦ ∑' n, dcD χ n z) s ∧ Summable (fun n ↦ dcD χ n s) := by
  obtain ⟨C, hC, hA⟩ := dcA_bounded hχ
  let a : ℝ := s.re / 2
  let M : ℝ := ‖s‖ + 1
  have ha : 0 < a := half_pos hs
  have hM : 0 ≤ M := by
    unfold M
    positivity

  let U : Set ℂ := {z | a < z.re} ∩ {z | ‖z‖ < M}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by dsimp [a]; linarith, by dsimp [M]; linarith⟩
  let g : ℕ → ℝ := fun n => (C * M) * ((n : ℝ) + 1) ^ (-a - 1)
  have hg : Summable g := (dc_power_summable (by linarith : -a - 1 < -1)).mul_left _
  have hb (n : ℕ) (z : ℂ) (hz : z ∈ U) : ‖dcD χ n z‖ ≤ g n := by
    have hz0 : 0 < z.re := ha.trans hz.1
    have hmz : ‖z‖ ≤ M := hz.2.le
    unfold dcD g
    rw [norm_mul, mul_assoc]
    apply mul_le_mul (hA _) ?_ (norm_nonneg _) hC
    refine (dcP_gap n z hz0).trans ?_
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hr : a < z.re := hz.1
    apply mul_le_mul hmz
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
      (by positivity) hM
  have hDiff := Complex.differentiableOn_tsum_of_summable_norm hg
    (fun n => (dcD_diff χ n).differentiableOn) hU hb
  refine ⟨hDiff.analyticOnNhd hU s hsU, ?_⟩
  exact (hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hb n s hsU)).of_norm

private theorem dcPartial (χ : DirichletCharacter ℂ N) (s : ℂ) (n : ℕ) :
    (∑ k ∈ Finset.range n, χ ((k : ZMod N) + 1) * dcP k s) =
      (∑ k ∈ Finset.range n, dcD χ k s) + dcA χ n * dcP n s := by
  induction n with
  | zero => simp [dcA]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, dcA_succ]
    unfold dcD
    rw [dcA_succ]
    ring

private theorem dcTerm (χ : DirichletCharacter ℂ N) (s : ℂ) (k : ℕ) :
    _root_.LSeries.term (χ ·) s (k + 1) = χ ((k : ZMod N) + 1) * dcP k s := by
  rw [_root_.LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
  simp [dcP, Nat.cast_add, Complex.ofReal_add, Complex.cpow_neg, div_eq_mul_inv]

private theorem dcLimit {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, _root_.LSeries.term (χ ·) s k)
      atTop (𝓝 (∑' n, dcD χ n s)) := by
  obtain ⟨C, hC, hA⟩ := dcA_bounded hχ
  have hd := (dcD_local hχ s hs).2.hasSum.tendsto_sum_nat
  have hz : Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
      by simpa only [Nat.cast_add, Nat.cast_one] using
        (tendsto_add_atTop_iff_nat 1).2 (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (tendsto_rpow_neg_atTop hs).comp ht
  have hbd : Tendsto (fun n => dcA χ n * dcP n s) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => ?_) (by simpa using hz.const_mul C)
    rw [norm_mul,dcP_norm]
    exact mul_le_mul_of_nonneg_right (hA _) (by positivity)
  apply (tendsto_add_atTop_iff_nat 1).mp
  refine (by simpa only [add_zero] using hd.add hbd :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.range n, dcD χ k s) + dcA χ n * dcP n s)
      atTop (𝓝 (∑' n, dcD χ n s))).congr (fun n => ?_)
  rw [← dcPartial, Finset.sum_range_succ', _root_.LSeries.term_zero, add_zero]
  exact Finset.sum_congr rfl (fun k _ => (dcTerm χ s k).symm)

theorem tendsto_sum_range_LSeries_of_ne_one {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, LSeries.term (χ ·) s k) atTop (𝓝 (LFunction χ s)) := by
  let F : ℂ → ℂ := fun z => ∑' n, dcD χ n z
  let S : Set ℂ := {s | 0 < s.re}
  have hF : AnalyticOnNhd ℂ F S := fun z hz => (dcD_local hχ z hz).1
  have hL : AnalyticOnNhd ℂ (LFunction χ) S :=
    fun _ _ => (differentiable_LFunction hχ).analyticAt _
  have hS : IsPreconnected S := (convex_halfSpace_re_gt (0 : ℝ)).isPreconnected
  have h2 : (2 : ℂ) ∈ S := by norm_num [S]
  have hevent : F =ᶠ[𝓝 (2 : ℂ)] LFunction χ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show 1 < (2 : ℂ).re by norm_num)] with t ht
    rw [LFunction_eq_LSeries χ ht]
    exact tendsto_nhds_unique (dcLimit hχ (zero_lt_one.trans ht))
      ((DirichletCharacter.LSeriesSummable_of_one_lt_re χ ht).hasSum.tendsto_sum_nat)
  rw [← hF.eqOn_of_preconnected_of_eventuallyEq hL hS h2 hevent hs]
  exact dcLimit hχ hs

theorem exists_analyticOnNhd_tendsto_sum_range_LSeries_of_ne_one (χ : DirichletCharacter ℂ N)
    (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 0 < s.re →
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, LSeries.term (χ ·) s k) atTop (𝓝 (F s)) := by
  exact ⟨LFunction χ, fun s _ => (differentiable_LFunction hχ).analyticAt s,
    fun _ hs => tendsto_sum_range_LSeries_of_ne_one hχ hs⟩

end DirichletCharacter

end
