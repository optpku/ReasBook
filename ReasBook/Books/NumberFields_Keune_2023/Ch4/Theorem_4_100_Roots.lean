/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.Tactic

@[expose] public noncomputable section
open Polynomial

namespace RealQuadratic

set_option maxHeartbeats 1600000 in
private lemma cf_eval_le_two {p : ℚ[X]} {x : ℝ}
    (hd : p.natDegree ≤ 2) (he : aeval x p = 0) :
    (p.coeff 0 : ℝ) + (p.coeff 1 : ℝ) * x +
      (p.coeff 2 : ℝ) * x ^ 2 = 0 := by
  rw [p.as_sum_range] at he
  rcases (show p.natDegree = 0 ∨ p.natDegree = 1 ∨ p.natDegree = 2 by omega) with d | d | d
  · have h1 : p.coeff 1 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have h2 : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simpa [d, Finset.sum_range_succ, h1, h2] using he
  · have h2 : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simpa [d, Finset.sum_range_succ, h2] using he
  · simpa [d, Finset.sum_range_succ] using he

set_option maxHeartbeats 1600000 in
private lemma cf_eval_monic_two {p : ℚ[X]} {x : ℝ}
    (hm : p.Monic) (hd : p.natDegree = 2) (he : aeval x p = 0) :
    x ^ 2 + (p.coeff 1 : ℝ) * x + (p.coeff 0 : ℝ) = 0 := by
  have h2 : p.coeff 2 = 1 := by
    rw [← hd]
    exact hm
  have e := cf_eval_le_two hd.le he
  rw [h2, Rat.cast_one] at e
  linear_combination e

set_option maxHeartbeats 1600000 in
private lemma cf_linear {x : ℝ} (hi : Irrational x) {u v : ℚ}
    (he : (u : ℝ) * x + (v : ℝ) = 0) : u = 0 ∧ v = 0 := by
  have hu : u = 0 := by
    by_contra hne
    have hne' : (u : ℝ) ≠ 0 := by exact_mod_cast hne
    apply hi
    refine ⟨-v / u, ?_⟩
    push_cast
    apply (div_eq_iff hne').2
    linear_combination -he
  subst u
  simp at he
  exact ⟨rfl, by exact_mod_cast he⟩

private lemma cf_clear_den (q : ℚ) :
    (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) := by
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def]
  field_simp

lemma cf_irr {x : ℝ} (h : IsQuadratic x) : Irrational x := by
  unfold IsQuadratic at h
  rintro ⟨q, rfl⟩
  have he : aeval (q : ℝ) (X - C q : ℚ[X]) = 0 := by simp
  have hd : minpoly ℚ (q : ℝ) ∣ (X - C q : ℚ[X]) :=
    minpoly.dvd ℚ (q : ℝ) he
  have hn := natDegree_le_of_dvd hd (X_sub_C_ne_zero q)
  rw [h, natDegree_X_sub_C] at hn
  omega

set_option maxHeartbeats 1600000 in
lemma cf_other {x : ℝ} (h : IsQuadratic x) :
    Irrational (conj x) ∧ x ≠ conj x := by
  have hi := cf_irr h
  constructor
  · rintro ⟨q, hq⟩
    apply hi
    refine ⟨-(minpoly ℚ x).coeff 1 - q, ?_⟩
    push_cast
    unfold conj at hq
    linarith
  · intro he
    apply hi
    refine ⟨-(minpoly ℚ x).coeff 1 / 2, ?_⟩
    push_cast
    unfold conj at he
    linarith

set_option maxHeartbeats 1600000 in
lemma cf_pair {x : ℝ} (h : IsQuadratic x) :
    ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℝ) * (x + conj x) = -(b : ℝ) ∧
      (a : ℝ) * x * conj x = (c : ℝ) := by
  unfold IsQuadratic at h
  have hx : IsIntegral ℚ x := by
    by_contra hn
    simp [minpoly, hn] at h
  let u : ℚ := (minpoly ℚ x).coeff 1
  let v : ℚ := (minpoly ℚ x).coeff 0
  have he : x ^ 2 + (u : ℝ) * x + (v : ℝ) = 0 :=
    cf_eval_monic_two (minpoly.monic hx) h (minpoly.aeval ℚ x)
  have hs : x + conj x = -(u : ℝ) := by
    unfold conj
    dsimp [u]
    ring
  have hp : x * conj x = (v : ℝ) := by
    change x * (-(u : ℝ) - x) = (v : ℝ)
    linear_combination -he
  refine ⟨(u.den : ℤ) * (v.den : ℤ),
    u.num * (v.den : ℤ), (u.den : ℤ) * v.num, ?_, ?_, ?_⟩
  · exact mul_ne_zero (by exact_mod_cast u.den_ne_zero)
      (by exact_mod_cast v.den_ne_zero)
  · rw [hs]
    push_cast
    linear_combination -(v.den : ℝ) * cf_clear_den u
  · rw [mul_assoc, hp]
    push_cast
    linear_combination (u.den : ℝ) * cf_clear_den v

set_option maxHeartbeats 1600000 in
lemma cf_of_pair {x y : ℝ} (hi : Irrational x) {a b c : ℤ}
    (ha : a ≠ 0) (hb : (a : ℝ) * (x + y) = -(b : ℝ))
    (hc : (a : ℝ) * x * y = (c : ℝ)) :
    IsQuadratic x ∧ conj x = y := by
  have ha' : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  let u : ℚ := (b : ℚ) / (a : ℚ)
  let v : ℚ := (c : ℚ) / (a : ℚ)
  have hu : (u : ℝ) = -(x + y) := by
    dsimp [u]
    push_cast
    apply (div_eq_iff ha').2
    linear_combination hb
  have hv : (v : ℝ) = x * y := by
    dsimp [v]
    push_cast
    apply (div_eq_iff ha').2
    linear_combination -hc
  have hroot : x ^ 2 + (u : ℝ) * x + (v : ℝ) = 0 := by
    rw [hu, hv]
    ring
  let P : ℚ[X] := X ^ 2 + C u * X + C v
  have hP2 : P.coeff 2 = 1 := by
    simp [P, coeff_add, coeff_X_pow]
  have hPle : P.natDegree ≤ 2 := by
    dsimp [P]
    compute_degree
  have hPd : P.natDegree = 2 := by
    apply le_antisymm hPle
    apply le_natDegree_of_ne_zero
    rw [hP2]
    exact one_ne_zero
  have hPm : P.Monic := by
    change P.coeff P.natDegree = 1
    rw [hPd, hP2]
  have hPe : aeval x P = 0 := by
    simpa [P] using hroot
  have hx : IsIntegral ℚ x := ⟨P, hPm, hPe⟩
  let p : ℚ[X] := minpoly ℚ x
  have hm : p.Monic := minpoly.monic hx
  have he : aeval x p = 0 := minpoly.aeval ℚ x
  have hdvd : p ∣ P := minpoly.dvd ℚ x hPe
  have hd : p.natDegree ≤ 2 := by
    exact (natDegree_le_of_dvd hdvd hPm.ne_zero).trans hPd.le
  have e := cf_eval_le_two hd he
  have hlin :
      p.coeff 1 - p.coeff 2 * u = 0 ∧
      p.coeff 0 - p.coeff 2 * v = 0 := by
    apply cf_linear hi
    push_cast
    linear_combination e - (p.coeff 2 : ℝ) * hroot
  have hd2 : p.natDegree = 2 := by
    by_contra hn
    have hlt : p.natDegree < 2 := by omega
    have h2 : p.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt hlt
    have h1 : p.coeff 1 = 0 := by
      simpa [h2] using hlin.1
    have h0 : p.coeff 0 = 0 := by
      simpa [h2] using hlin.2
    have hl : p.coeff p.natDegree = 1 := hm
    rcases (show p.natDegree = 0 ∨ p.natDegree = 1 by omega) with d | d
    · rw [d, h0] at hl
      exact zero_ne_one hl
    · rw [d, h1] at hl
      exact zero_ne_one hl
  have h2 : p.coeff 2 = 1 := by
    rw [← hd2]
    exact hm
  have h1 : p.coeff 1 = u := by
    have ht := hlin.1
    rw [h2, one_mul] at ht
    exact sub_eq_zero.mp ht
  refine ⟨hd2, ?_⟩
  change -(p.coeff 1 : ℝ) - x = y
  rw [h1, hu]
  ring

end RealQuadratic
