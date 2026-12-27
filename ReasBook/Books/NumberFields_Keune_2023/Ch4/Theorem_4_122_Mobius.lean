/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

noncomputable section

open Finset

def unitEnds (x t d : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ (Real.gaussMap^[n]) t = x ∧
    d = ∏ i ∈ Finset.range n, (Real.gaussMap^[i + 1]) t

set_option maxHeartbeats 1600000 in
private lemma gauss_digit (k : ℤ) {z : ℝ} (hz : 1 < z) :
    Real.gaussMap ((k : ℝ) + 1 / z) = z := by
  have hz0 : 0 < z := by linarith
  have hi : 0 < 1 / z := by positivity
  have hi' : 1 / z < 1 := by
    apply (div_lt_iff₀ hz0).2
    linarith
  have hf : ⌊(k : ℝ) + 1 / z⌋ = k := by
    apply Int.floor_eq_iff.mpr
    constructor <;> linarith
  change (((k : ℝ) + 1 / z) -
    (⌊(k : ℝ) + 1 / z⌋ : ℝ))⁻¹ = z
  rw [hf, add_sub_cancel_left, one_div, inv_inv]

private lemma unitEnds_digit {x : ℝ} (hx : 1 < x) (k : ℤ) :
    unitEnds x ((k : ℝ) + 1 / x) x := by
  refine ⟨1, by omega, ?_, ?_⟩
  · simpa using gauss_digit k hx
  · simpa using (gauss_digit k hx).symm

private lemma unitEnds_prepend {x z d : ℝ} (hz : 1 < z)
    (k : ℤ) (h : unitEnds x z d) :
    unitEnds x ((k : ℝ) + 1 / z) (z * d) := by
  obtain ⟨n, hn, hnx, hd⟩ := h
  have hg := gauss_digit k hz
  refine ⟨n + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hg, hnx]
  · rw [Finset.prod_range_succ', hd]
    rw [one_div] at hg
    simp [Function.iterate_succ_apply, hg, mul_comm]

set_option maxHeartbeats 1600000 in
private lemma int_unit_factors (a b : ℤ) (ha : 0 < a)
    (hab : a * b = 1) : a = 1 ∧ b = 1 := by
  have hb : 0 < b := by
    by_contra! hb
    have h := mul_nonpos_of_nonneg_of_nonpos (le_of_lt ha) hb
    omega
  have h := mul_nonneg (show 0 ≤ a - 1 by omega)
    (show 0 ≤ b - 1 by omega)
  have hab' : a + b ≤ 2 := by nlinarith
  omega

set_option maxHeartbeats 1600000 in
private lemma unitEnds_two {x : ℝ} (hx : 1 < x) (k : ℤ) :
    unitEnds x ((k : ℝ) + 1 / (1 + 1 / x)) (x + 1) := by
  have hx0 : 0 < x := by linarith
  have hz : 1 < 1 + 1 / x := by
    have : 0 < 1 / x := by positivity
    linarith
  have h : unitEnds x (1 + 1 / x) x := by
    simpa using unitEnds_digit hx (1 : ℤ)
  have hd : (1 + 1 / x) * x = x + 1 := by
    field_simp
  rw [← hd]
  exact unitEnds_prepend hz k h

set_option maxHeartbeats 1600000 in
private lemma unit_mob_aux (x : ℝ) (hx : 1 < x)
    (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1)
    (hs : 0 < s) (hsq : s < q) :
    unitEnds x (((p : ℝ) * x + r) / ((q : ℝ) * x + s))
      ((q : ℝ) * x + s) := by
  have hq : 0 < q := by omega
  have hq2 : 2 ≤ q := by omega
  let k : ℤ := p / q
  let u : ℤ := p % q
  let v : ℤ := r - k * s
  have hp : p = k * q + u := by
    dsimp [k, u]
    have h := Int.emod_add_mul_ediv p q
    linarith [mul_comm q (p / q)]
  have hr : r = k * s + v := by
    dsimp [v]
    ring
  have hu0 : 0 ≤ u := by
    exact Int.emod_nonneg p (ne_of_gt hq)
  have huq : u < q := by
    exact Int.emod_lt_of_pos p hq
  have hdet' : u * s - q * v = 1 ∨ u * s - q * v = -1 := by
    have heq : p * s - q * r = u * s - q * v := by
      rw [hp, hr]
      ring
    rw [← heq]
    exact hdet
  have hdet_lo : -1 ≤ u * s - q * v := by omega
  have hdet_hi : u * s - q * v ≤ 1 := by omega
  have hu : 0 < u := by
    by_contra! h
    have hu' : u = 0 := by omega
    rw [hu'] at hdet'
    rcases hdet' with h | h
    · have hab : q * (-v) = 1 := by nlinarith
      obtain ⟨hq', _⟩ := int_unit_factors q (-v) hq hab
      omega
    · have hab : q * v = 1 := by nlinarith
      obtain ⟨hq', _⟩ := int_unit_factors q v hq hab
      omega
  have hv : 0 ≤ v := by
    by_contra! h
    have h₁ := mul_nonneg hu0 (le_of_lt hs)
    have h₂ := mul_nonneg (le_of_lt hq)
      (show 0 ≤ -v - 1 by omega)
    nlinarith
  have hvu : v ≤ u := by
    by_contra! h
    have h₁ := mul_nonneg hu0 (show 0 ≤ q - s by omega)
    have h₂ := mul_nonneg (le_of_lt hq)
      (show 0 ≤ v - u - 1 by omega)
    nlinarith
  have hvs : v ≤ s := by
    by_contra! h
    have h₁ := mul_nonneg (show 0 ≤ q - u by omega)
      (le_of_lt hs)
    have h₂ := mul_nonneg (le_of_lt hq)
      (show 0 ≤ v - s - 1 by omega)
    nlinarith
  have hx0 : 0 < x := by linarith
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have hvR : 0 ≤ (v : ℝ) := by exact_mod_cast hv
  have huqR : (u : ℝ) < q := by exact_mod_cast huq
  have hvsR : (v : ℝ) ≤ s := by exact_mod_cast hvs
  have hA : 0 < (q : ℝ) * x + s := by positivity
  have hB : 0 < (u : ℝ) * x + v := by positivity
  let z : ℝ := ((q : ℝ) * x + s) / ((u : ℝ) * x + v)
  have hz : 1 < z := by
    dsimp [z]
    apply (lt_div_iff₀ hB).2
    have hm := mul_lt_mul_of_pos_right huqR hx0
    linarith
  have hpR : (p : ℝ) = (k : ℝ) * q + u := by
    exact_mod_cast hp
  have hrR : (r : ℝ) = (k : ℝ) * s + v := by
    exact_mod_cast hr
  have ht : ((p : ℝ) * x + r) / ((q : ℝ) * x + s) =
      (k : ℝ) + 1 / z := by
    dsimp [z]
    rw [one_div, inv_div, hpR, hrR]
    field_simp
    ring
  have hd : z * ((u : ℝ) * x + v) = (q : ℝ) * x + s := by
    dsimp [z]
    exact div_mul_cancel₀ _ (ne_of_gt hB)
  have htail : unitEnds x z ((u : ℝ) * x + v) := by
    by_cases hv0 : v = 0
    · have hus : u * s = 1 := by
        rw [hv0] at hdet'
        have hpos := mul_pos hu hs
        rcases hdet' with h | h <;> nlinarith
      obtain ⟨hu1, hs1⟩ := int_unit_factors u s hu hus
      have hz' : z = (q : ℝ) + 1 / x := by
        dsimp [z]
        rw [hv0, hu1, hs1]
        push_cast
        field_simp
        ring
      rw [hz', hv0, hu1]
      simpa using unitEnds_digit hx q
    · by_cases hvu' : v = u
      · have hus : u * (q - s) = 1 := by
          rw [hvu'] at hdet'
          have hpos := mul_pos hu (show 0 < q - s by omega)
          rcases hdet' with h | h <;> nlinarith
        obtain ⟨hu1, hqs⟩ := int_unit_factors u (q - s) hu hus
        have hv1 : v = 1 := by omega
        have hq' : q = s + 1 := by omega
        have hz' : z = (s : ℝ) + 1 / (1 + 1 / x) := by
          dsimp [z]
          rw [hu1, hv1, hq']
          push_cast
          have hx1 : 0 < x + 1 := by linarith
          have hi : 0 < 1 + 1 / x := by positivity
          field_simp
          ring
        rw [hz', hu1, hv1]
        simpa using unitEnds_two hx s
      · have hvpos : 0 < v := by omega
        have hvult : v < u := by omega
        have hdet'' : q * v - u * s = 1 ∨ q * v - u * s = -1 := by
          omega
        exact unit_mob_aux x hx q u s v hdet'' hvpos hvult
  rw [ht]
  have hfull := unitEnds_prepend hz k htail
  rw [hd] at hfull
  exact hfull
termination_by q.toNat
decreasing_by omega

lemma unit_mob (x : ℝ) (hx : 1 < x) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1)
    (hs : 0 < s) (hsq : s < q) :
    ∃ n : ℕ, 0 < n ∧
      (Real.gaussMap^[n]) (((p : ℝ) * x + r) / ((q : ℝ) * x + s)) = x ∧
      (q : ℝ) * x + s = ∏ i ∈ Finset.range n,
        (Real.gaussMap^[i + 1]) (((p : ℝ) * x + r) / ((q : ℝ) * x + s)) := by
  exact unit_mob_aux x hx p q r s hdet hs hsq

set_option maxHeartbeats 1600000 in
lemma unit_cycle (x y v : ℝ) (hx : 1 < x) (hy : -1 < y)
    (hy0 : y < 0) (p q r s : ℤ)
    (hdet : p * s - q * r = 1 ∨ p * s - q * r = -1)
    (hq : 0 < q) (hs : 0 ≤ s) (hsq : s ≤ q)
    (hd : (q : ℝ) * x + s = v)
    (he : (p : ℝ) * x + r = x * v)
    (hy' : (p : ℝ) * y + r = y * ((q : ℝ) * y + s)) :
    unitEnds x x v := by
  have hx0 : 0 < x := by linarith
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hsR : 0 ≤ (s : ℝ) := by exact_mod_cast hs
  have hv : 0 < v := by
    rw [← hd]
    positivity
  have he' : (p : ℝ) * x + r = x * ((q : ℝ) * x + s) := by
    rw [hd]
    exact he
  have hp_formula : (p : ℝ) = (q : ℝ) * (x + y) + s := by
    apply mul_right_cancel₀ (show x - y ≠ 0 by linarith)
    nlinarith [he', hy']
  have hpR : 0 < (p : ℝ) := by
    have hxy : 0 < x + y := by linarith
    rw [hp_formula]
    positivity
  have hr_formula : (r : ℝ) = -(q : ℝ) * x * y := by
    rw [hp_formula] at he'
    nlinarith [he']
  have hrR : 0 < (r : ℝ) := by
    rw [hr_formula]
    have hm := mul_neg_of_pos_of_neg (mul_pos hqR hx0) hy0
    nlinarith
  have hr : 0 < r := by exact_mod_cast hrR
  by_cases hs0 : s = 0
  · have hqr : q * r = 1 := by
      rw [hs0] at hdet
      have hpos := mul_pos hq hr
      rcases hdet with h | h <;> nlinarith
    obtain ⟨hq1, hr1⟩ := int_unit_factors q r hq hqr
    have hvx : v = x := by
      rw [hq1, hs0] at hd
      simpa using hd.symm
    have heq : (p : ℝ) * x + 1 = x * x := by
      rw [hr1, hvx] at he
      simpa using he
    have hfix : (p : ℝ) + 1 / x = x := by
      field_simp
      nlinarith [heq]
    have h := unitEnds_digit hx p
    rw [hfix] at h
    rw [hvx]
    exact h
  · by_cases hseq : s = q
    · have hprR : 0 < (p : ℝ) - r := by
        have h₁ : 0 < (p : ℝ) - (q : ℝ) * y := by
          have hm := mul_neg_of_pos_of_neg hqR hy0
          linarith
        have h₂ : 0 < y + 1 := by linarith
        have hm := mul_pos h₁ h₂
        rw [hseq] at hy'
        nlinarith [hy', hm]
      have hpr : 0 < p - r := by exact_mod_cast hprR
      have hprod : q * (p - r) = 1 := by
        rw [hseq] at hdet
        have hpos := mul_pos hq hpr
        rcases hdet with h | h <;> nlinarith
      obtain ⟨hq1, hpr1⟩ := int_unit_factors q (p - r) hq hprod
      have hs1 : s = 1 := by omega
      have hr' : r = p - 1 := by omega
      have hvx : v = x + 1 := by
        rw [hq1, hs1] at hd
        simpa using hd.symm
      have heq : (p : ℝ) * x + ((p : ℝ) - 1) = x * (x + 1) := by
        rw [hr', hvx] at he
        push_cast at he
        exact he
      have hfix : ((p - 1 : ℤ) : ℝ) + 1 / (1 + 1 / x) = x := by
        push_cast
        have hx1 : 0 < x + 1 := by linarith
        have hi : 0 < 1 + 1 / x := by positivity
        field_simp
        nlinarith [heq]
      have h := unitEnds_two hx (p - 1)
      rw [hfix] at h
      rw [hvx]
      exact h
    · have hspos : 0 < s := by omega
      have hslt : s < q := by omega
      have h : unitEnds x
          (((p : ℝ) * x + r) / ((q : ℝ) * x + s))
          ((q : ℝ) * x + s) :=
        unit_mob x hx p q r s hdet hspos hslt
      have hfix : ((p : ℝ) * x + r) / ((q : ℝ) * x + s) = x := by
        rw [hd, he]
        exact mul_div_cancel_right₀ x (ne_of_gt hv)
      rw [hfix, hd] at h
      exact h

end

end RealQuadratic
