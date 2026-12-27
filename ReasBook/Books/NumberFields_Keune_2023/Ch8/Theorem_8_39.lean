/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Definition_8_37
public import Mathlib.NumberTheory.LSeries.SumCoeff

/-! # Theorem 8.12 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace NumberTheory.LSeries

open Filter Complex Real MeasureTheory Finset Asymptotics
open scoped Topology Asymptotics

theorem converges_of_sum_isBigO (f : ℕ → ℂ) {α : ℝ} (hα : 0 ≤ α)
    (hO : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ α))
    {s : ℂ} (hs : α < s.re) : Converges f s := by
  let c : ℕ → ℂ := fun n ↦ if n = 0 then 0 else f n
  have hc0 : c 0 = 0 := if_pos rfl
  have hI (n : ℕ) : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h0 (n : ℕ) : 0 ∉ Finset.Icc 1 n := by simp
  have hsum (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, c k = ∑ k ∈ Finset.Icc 1 n, f k := by
    rw [hI n, Finset.sum_insert (h0 n), hc0, zero_add]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact h0 n hk
    exact if_neg hk0
  have hO' : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 0 n, c k) =O[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ α) := by
    simpa only [hsum] using hO
  have h2 := Complex.ne_zero_of_re_pos (hα.trans_lt hs)
  have hexp : (-s - 1).re + α < -1 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
    linarith
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp tendsto_natCast_atTop_atTop
  change ∃ a : ℂ, Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,
    _root_.LSeries.term f s k) atTop (𝓝 a)
  refine ⟨_, (tendsto_sum_mul_atTop_nhds_one_sub_integral₀
    (f := fun x ↦ (x : ℂ) ^ (-s)) (l := 0) _ hc0 ?_ ?_ ?_ ?_
    (integrableAtFilter_rpow_atTop_iff.mpr hexp)).congr' ?_⟩
  · intro t ht
    exact differentiableAt_id.ofReal_cpow_const (zero_lt_one.trans_le ht).ne'
      (neg_ne_zero.mpr h2)
  · exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi <|
      integrableOn_Ioi_deriv_ofReal_cpow zero_lt_one
        (by simpa using! hα.trans_lt hs)).locallyIntegrableOn
  · refine (IsBigO.mul_atTop_rpow_natCast_of_isBigO_rpow (-s.re) _ _ ?_ hO' ?_).trans_tendsto hlim
    · exact isBigO_norm_left.mp <|
        (norm_ofReal_cpow_eventually_eq_atTop _).isBigO.natCast_atTop
    · linarith
  · refine IsBigO.mul_atTop_rpow_of_isBigO_rpow (-(s + 1).re) α _ ?_ ?_
      (by rw [← Complex.neg_re, neg_add'])
    · simpa [-neg_add_rev, neg_add'] using! isBigO_deriv_ofReal_cpow_const_atTop _
    · exact (hO'.comp_tendsto tendsto_nat_floor_atTop).trans <|
        isEquivalent_nat_floor.isBigO.rpow hα (eventually_ge_atTop 0)
  · filter_upwards with n
    simp only [hI n, Finset.sum_insert (h0 n), hc0, mul_zero, zero_add,
      Complex.ofReal_natCast]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact h0 n hk
    simp [c, hk0, _root_.LSeries.term_of_ne_zero, Complex.cpow_neg, div_eq_mul_inv,
      mul_comm]

theorem abscissaOfConvergence_le_of_sum_isBigO (f : ℕ → ℂ) {α : ℝ} (hα : 0 ≤ α)
    (hO : (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, f n) =O[atTop] (fun N : ℕ ↦ (N : ℝ) ^ α)) :
    abscissaOfConvergence f ≤ (α : EReal) := by
  by_contra h
  obtain ⟨x, hx, hx'⟩ := EReal.lt_iff_exists_real_btwn.mp (lt_of_not_ge h)
  have hxα : α < x := by simpa using hx
  have hc : Converges f (x : ℂ) :=
    converges_of_sum_isBigO f hα hO (by simpa using hxα)
  unfold abscissaOfConvergence at hx'
  apply not_le_of_gt hx'
  exact sInf_le ⟨x, hc, rfl⟩

end NumberTheory.LSeries
