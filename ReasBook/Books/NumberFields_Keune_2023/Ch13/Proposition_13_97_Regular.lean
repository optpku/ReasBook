/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Fibers
public import NumberFields_Keune_2023.Ch8.Theorem_8_65_Mellin

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open Filter Asymptotics
set_option maxHeartbeats 1300000 in
lemma regular (f : ℕ → ℕ) (c : ℝ)
    (d : ℕ) (hd : 0 < d)
    (h : (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, f k : ℕ) : ℝ) - c * n)
      =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (d : ℝ)))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | 1 - (d : ℝ)⁻¹ < s.re} ∧
      ∀ s : ℂ, 1 < s.re →
        F s + (c : ℂ) * riemannZeta s = LSeries (fun n => (f n : ℂ)) s := by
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
  exact ⟨F,hF,fun s hs => by simpa only [Complex.ofReal_natCast] using hmatch s hs⟩

set_option maxHeartbeats 1300000 in
lemma continue_of_rate (c : ℝ)
    (h : ∀ C : M.RayClassGroup,
      (fun n : ℕ => ((∑ k ∈ Finset.Icc 1 n, rayClassCoeff M C k : ℕ) : ℝ) - c * n)
      =O[atTop] (fun n => (n : ℝ) ^ (1 - 1 / (Module.finrank ℚ K : ℝ))))
    {χ : DirichletChar K M} (hχ : χ ≠ 1) :
    ∃ F : ℂ → ℂ,
      AnalyticOn ℂ F {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
        ∀ s : ℂ, 1 < s.re → F s = dirichletCharLSeries M χ s := by
  letI : Finite M.RayClassGroup := finite_ray M
  letI : Fintype M.RayClassGroup := @Fintype.ofFinite _ (finite_ray M)
  choose F hd hf using fun C => regular _ _ _ Module.finrank_pos (h C)
  refine ⟨fun s => ∑ C, (χ C : ℂ) * F C s,?_,?_⟩
  · have ho : IsOpen {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    apply AnalyticOnNhd.analyticOn
    apply DifferentiableOn.analyticOnNhd _ ho
    exact DifferentiableOn.fun_sum fun C _ => (hd C).const_mul _
  · intro s hs
    rw [expand M χ hs]
    symm
    calc
      _ = ∑ C, (χ C : ℂ) * (F C s + (c : ℂ) * riemannZeta s) := by
        apply Finset.sum_congr rfl
        intro C _
        rw [hf C s hs,group_norm M C hs]
      _ = _ := by
        simp_rw [mul_add]
        rw [Finset.sum_add_distrib,← Finset.sum_mul,character_cancel M hχ,zero_mul,add_zero]

end NumberField.Modulus.NFRay
