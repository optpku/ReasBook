/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch8.Proposition_8_63
public import NumberFields_Keune_2023.ReasLib.NumberTheory.NumberField.Ideal.CountingAsymptotics
public import NumberFields_Keune_2023.Ch8.Theorem_8_65_Mellin
public import NumberFields_Keune_2023.Ch8.Theorem_8_65_Pole
public import NumberFields_Keune_2023.Ch8.Theorem_8_65_PartialZeta
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.NumberField.DedekindZeta

/-! # Theorem 8.20 · Keune, *Number Fields* -/

@[expose] public section

universe u

open Filter
open scoped NumberField Topology

namespace NumberField

open Asymptotics

lemma zeta_of_rate (f : ℕ → ℕ) (c : ℝ) (hc : c ≠ 0)
    (d : ℕ) (hd : 0 < d)
    (h : (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, f k : ℕ) : ℝ) - c * n)
      =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (d : ℝ))))
    (g : ℂ → ℂ)
    (hg : ∀ s : ℂ, g s = LSeries (fun n => (f n : ℂ)) s) :
    ∃ G : ℂ → ℂ,
      MeromorphicOn G {s : ℂ | 1 - (d : ℝ)⁻¹ < s.re} ∧
      (∀ s : ℂ, 1 < s.re → G s = g s) ∧
      (∀ s : ℂ, 1 - (d : ℝ)⁻¹ < s.re →
        meromorphicOrderAt G s < 0 → s = 1) ∧
      meromorphicOrderAt G 1 = -1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hd)
  have ha : 0 ≤ 1 - (d : ℝ)⁻¹ := by
    apply sub_nonneg.mpr
    rw [← one_div, div_le_iff₀ hdR, one_mul]
    exact hd1
  have ha1 : 1 - (d : ℝ)⁻¹ < 1 :=
    sub_lt_self 1 (inv_pos.mpr hdR)
  have hpos : ∀ n : ℕ, 0 ≤ (f n : ℝ) := by
    intro n
    positivity
  have hO :
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (f k : ℝ)) - c * n)
        =O[atTop] (fun n => (n : ℝ) ^ (1 - (d : ℝ)⁻¹)) := by
    simpa only [Nat.cast_sum, one_div] using h
  have hpow :
      (fun n : ℕ => (n : ℝ) ^ (1 - (d : ℝ)⁻¹))
        =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast hn
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
    rw [one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hn0 _),
      Real.norm_of_nonneg (Real.rpow_nonneg hn0 _)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 ha1.le
  have herr :
      (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (f k : ℝ)) - c * n)
        =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) :=
    hO.trans hpow
  have hid :
      (fun n : ℕ => (n : ℝ))
        =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    simpa only [Real.rpow_one] using
      (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  have hlin :
      (fun n : ℕ => c * (n : ℝ))
        =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) :=
    hid.const_mul_left c
  have hmain :
      (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (f k : ℝ))
        =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    have hadd :
        (fun n : ℕ =>
          ((∑ k ∈ Finset.Icc 1 n, (f k : ℝ)) - c * n) + c * n)
          =O[atTop] (fun n => (n : ℝ) ^ (1 : ℝ)) :=
      herr.add hlin
    simpa only [sub_add_cancel] using hadd
  obtain ⟨F, hF, hmatch⟩ :=
    zeta_mellin (fun n : ℕ => (f n : ℝ)) hpos c
      (1 - (d : ℝ)⁻¹) ha ha1 hmain hO
  refine zeta_pole ha ha1 c hc g F hF ?_
  intro s hs
  rw [hg s]
  simpa only [Complex.ofReal_natCast] using hmatch s hs

theorem exists_meromorphicOn_partialZeta_halfPlane (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
        (∀ s : ℂ, 1 < s.re → F s = partialZeta K C s) ∧
          (∀ s : ℂ, 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re →
            meromorphicOrderAt F s < 0 → s = 1) ∧
            meromorphicOrderAt F 1 = -1 := by
  have hc : partialZetaResidue K ≠ 0 := by
    intro h
    apply dedekindZeta_residue_ne_zero K
    have hd : dedekindZeta_residue K = partialZetaResidue K * (classNumber K : ℝ) := by
      unfold dedekindZeta_residue partialZetaResidue
      rw [div_mul_eq_mul_div]
    rw [hd, h, zero_mul]
  exact zeta_of_rate (Ideal.countOfNormInClass K C) _ hc _ Module.finrank_pos
    (Ideal.countOfNormLeInClass_isBigO_sub_partialZetaResidue_mul K C)
    (partialZeta K C) (fun _ => rfl)

theorem exists_meromorphicOn_dedekindZeta_halfPlane_of_sum (K : Type u) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
        (∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s) ∧
          (∀ s : ℂ, 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re →
            meromorphicOrderAt F s < 0 → s = 1) ∧
            meromorphicOrderAt F 1 = -1 := by
  exact zeta_of_rate (Ideal.countOfNorm K) _ (dedekindZeta_residue_ne_zero K)
    _ Module.finrank_pos (Ideal.countOfNormLe_isBigO_sub_dedekindZetaResidue_mul K)
    (dedekindZeta K) (dedekindZeta_eq_LSeries_countOfNorm K)

theorem tendsto_sub_one_mul_partialZeta_nhdsGT (K : Type u) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) :
    Tendsto (fun s : ℝ ↦ (s - 1) * partialZeta K C s) (𝓝[>] 1) (𝓝 (partialZetaResidue K)) :=
  by
    refine LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
      (fun n => (Ideal.countOfNormInClass K C n : ℝ)) ?_ (fun _ => Nat.cast_nonneg _)
    refine ((Ideal.tendsto_norm_le_and_mk_eq_div_atTop K C).comp
      tendsto_natCast_atTop_atTop).congr fun N => ?_
    simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    rw [← Ideal.countOfNormLeInClass_eq_card]
    rfl

theorem dedekindZeta_residue_eq_classNumber_mul_partialZetaResidue (K : Type u) [Field K]
    [NumberField K] :
    dedekindZeta_residue K = partialZetaResidue K * (classNumber K : ℝ) :=
  by
    unfold dedekindZeta_residue partialZetaResidue
    rw [div_mul_eq_mul_div]

end NumberField
