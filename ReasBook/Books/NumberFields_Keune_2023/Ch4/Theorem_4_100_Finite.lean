/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Recurrence
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace RealQuadratic

set_option maxHeartbeats 1600000 in
lemma cf_finite (D : ℤ) :
    Set.Finite {x : ℝ | ∃ y : ℝ, 1 < x ∧ -1 < y ∧ y < 0 ∧ cfRel D x y} := by
  let I : Set ℤ := Set.Icc (-(D + 1)) (D + 1)
  have hI : I.Finite := Set.finite_Icc _ _
  have hbound (z : ℤ) (hz : z ^ 2 ≤ D) : z ∈ I := by
    change -(D + 1) ≤ z ∧ z ≤ D + 1
    constructor
    · nlinarith [sq_nonneg (z + 1), sq_nonneg z]
    · nlinarith [sq_nonneg (z - 1), sq_nonneg z]
  let f : ℤ × ℤ → ℝ := fun p =>
    (-(p.2 : ℝ) + Real.sqrt (D : ℝ)) / (2 * (p.1 : ℝ))
  let g : ℤ × ℤ → ℝ := fun p =>
    (-(p.2 : ℝ) - Real.sqrt (D : ℝ)) / (2 * (p.1 : ℝ))
  refine (((hI.prod hI).image f).union ((hI.prod hI).image g)).subset ?_
  rintro x ⟨y, hx, _hy₁, hy, a, b, c, ha, hs, hp, hd⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha
  have hdisc : ((a : ℝ) * (x - y)) ^ 2 = (D : ℝ) := by
    calc
      _ = ((a : ℝ) * (x + y)) ^ 2 -
          4 * (a : ℝ) * ((a : ℝ) * x * y) := by ring
      _ = (D : ℝ) := by
        rw [hs, hp, ← hd]
        push_cast
        ring
  have hD : (0 : ℝ) ≤ (D : ℝ) := by
    rw [← hdisc]
    exact sq_nonneg _
  have hxy : 1 < x - y := by linarith
  have haSq : (a : ℝ) ^ 2 ≤ (D : ℝ) := by
    have ht : 0 ≤ (x - y) ^ 2 - 1 := by
      nlinarith [sq_nonneg (x - y - 1)]
    rw [← hdisc, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg (a : ℝ)) ht]
  have hbSq : (b : ℝ) ^ 2 ≤ (D : ℝ) := by
    have hprod : x * y ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_lt hy)
    have ht : 0 ≤ (x - y) ^ 2 - (x + y) ^ 2 := by
      nlinarith
    calc
      (b : ℝ) ^ 2 = ((a : ℝ) * (x + y)) ^ 2 := by
        rw [hs, neg_sq]
      _ ≤ ((a : ℝ) * (x - y)) ^ 2 := by
        rw [mul_pow, mul_pow]
        nlinarith [mul_nonneg (sq_nonneg (a : ℝ)) ht]
      _ = (D : ℝ) := hdisc
  have haI : a ∈ I := hbound a (by exact_mod_cast haSq)
  have hbI : b ∈ I := hbound b (by exact_mod_cast hbSq)
  have hab : (a, b) ∈ I ×ˢ I := ⟨haI, hbI⟩
  have hden : 2 * (a : ℝ) ≠ 0 := mul_ne_zero (by norm_num) haR
  have hroot : ((a : ℝ) * (x - y)) ^ 2 =
      (Real.sqrt (D : ℝ)) ^ 2 := by
    rw [Real.sq_sqrt hD]
    exact hdisc
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hroot with hpos | hneg
  · left
    refine ⟨(a, b), hab, ?_⟩
    change (-(b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ)) = x
    apply (div_eq_iff hden).2
    linarith
  · right
    refine ⟨(a, b), hab, ?_⟩
    change (-(b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (a : ℝ)) = x
    apply (div_eq_iff hden).2
    linarith

end RealQuadratic
