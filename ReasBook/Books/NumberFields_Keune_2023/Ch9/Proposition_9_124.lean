/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_124_QuadraticCharacters
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum

/-! # Proposition 9.68 · Keune, *Number Fields* -/

@[expose] public section

namespace DirichletCharacter

theorem gaussSum_chiNegOne_eq_sqrt_neg_four :
    gaussSum chiNegOne ZMod.stdAddChar = Complex.sqrt (-4 : ℂ) := by
  have hu : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have hc (a : ZMod 4) : chiNegOne a = (ZMod.χ₄ a : ℂ) := rfl
  have he (j : ℕ) : ZMod.stdAddChar (j : ZMod 4) = Complex.I ^ j := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    calc
      _ = Complex.exp (↑j * (↑Real.pi / 2 * Complex.I)) := by
        congr 1
        push_cast
        ring
      _ = _ := by rw [Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
  have h1 := he 1
  have h3 := he 3
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3
  have hi3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, Complex.I_sq, neg_one_mul]
  have hs : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  unfold gaussSum
  rw [hu]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [hc, show ZMod.χ₄ 0 = (0 : ℤ) by decide,
    show ZMod.χ₄ 1 = (1 : ℤ) by decide,
    show ZMod.χ₄ 2 = (0 : ℤ) by decide,
    show ZMod.χ₄ 3 = (-1 : ℤ) by decide,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
    h1, h3, pow_one, hi3]
  norm_num [Complex.sqrt_eq_real_add_ite, hs]
  ring

theorem gaussSum_chiTwo_eq_sqrt_eight :
    gaussSum chiTwo ZMod.stdAddChar = Complex.sqrt (8 : ℂ) := by
  have hu : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  have hc (a : ZMod 8) : chiTwo a = (ZMod.χ₈ a : ℂ) := rfl
  let z : ℂ := Complex.exp (↑(Real.pi / 4) * Complex.I)
  have he (j : ℕ) : ZMod.stdAddChar (j : ZMod 8) = z ^ j := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 := he 1
  have h3 := he 3
  have h5 := he 5
  have h7 := he 7
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h5 h7
  have hz : z = (↑(Real.sqrt 2) / 2 : ℂ) + ↑(Real.sqrt 2) / 2 * Complex.I := by
    dsimp [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have hz2 : z ^ 2 = Complex.I := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    calc
      _ = Complex.exp (↑Real.pi / 2 * Complex.I) := by
        congr 1
        push_cast
        ring
      _ = _ := Complex.exp_pi_div_two_mul_I
  have hz3 : z ^ 3 = Complex.I * z := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hz2]
  have hz4 : z ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hz2, Complex.I_sq]
  have hz5 : z ^ 5 = -z := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, hz4, neg_one_mul]
  have hz7 : z ^ 7 = -(Complex.I * z) := by
    rw [show (7 : ℕ) = 4 + 3 by decide, pow_add, hz4, hz3, neg_one_mul]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
  unfold gaussSum
  rw [hu]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [hc, show ZMod.χ₈ 0 = (0 : ℤ) by decide,
    show ZMod.χ₈ 1 = (1 : ℤ) by decide,
    show ZMod.χ₈ 2 = (0 : ℤ) by decide,
    show ZMod.χ₈ 3 = (-1 : ℤ) by decide,
    show ZMod.χ₈ 4 = (0 : ℤ) by decide,
    show ZMod.χ₈ 5 = (-1 : ℤ) by decide,
    show ZMod.χ₈ 6 = (0 : ℤ) by decide,
    show ZMod.χ₈ 7 = (1 : ℤ) by decide,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
    h1, h3, h5, h7, pow_one, hz3, hz5, hz7]
  rw [hz]
  norm_num [Complex.sqrt_eq_real_add_ite, hs8]
  ring_nf
  norm_num [Complex.I_sq, hs8]
  ring

theorem gaussSum_chiNegTwo_eq_sqrt_neg_eight :
    gaussSum chiNegTwo ZMod.stdAddChar = Complex.sqrt (-8 : ℂ) := by
  have hu : (Finset.univ : Finset (ZMod 8)) = {0, 1, 2, 3, 4, 5, 6, 7} := by decide
  have hc (a : ZMod 8) : chiNegTwo a = (ZMod.χ₈' a : ℂ) := rfl
  let z : ℂ := Complex.exp (↑(Real.pi / 4) * Complex.I)
  have he (j : ℕ) : ZMod.stdAddChar (j : ZMod 8) = z ^ j := by
    rw [← Int.cast_natCast, ZMod.stdAddChar_coe]
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have h1 := he 1
  have h3 := he 3
  have h5 := he 5
  have h7 := he 7
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h3 h5 h7
  have hz : z = (↑(Real.sqrt 2) / 2 : ℂ) + ↑(Real.sqrt 2) / 2 * Complex.I := by
    dsimp [z]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    rfl
  have hz2 : z ^ 2 = Complex.I := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    calc
      _ = Complex.exp (↑Real.pi / 2 * Complex.I) := by
        congr 1
        push_cast
        ring
      _ = _ := Complex.exp_pi_div_two_mul_I
  have hz3 : z ^ 3 = Complex.I * z := by
    rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, hz2]
  have hz4 : z ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hz2, Complex.I_sq]
  have hz5 : z ^ 5 = -z := by
    rw [show (5 : ℕ) = 4 + 1 by decide, pow_succ, hz4, neg_one_mul]
  have hz7 : z ^ 7 = -(Complex.I * z) := by
    rw [show (7 : ℕ) = 4 + 3 by decide, pow_add, hz4, hz3, neg_one_mul]
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hs8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hs4]
  unfold gaussSum
  rw [hu]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  simp only [hc, show ZMod.χ₈' 0 = (0 : ℤ) by decide,
    show ZMod.χ₈' 1 = (1 : ℤ) by decide,
    show ZMod.χ₈' 2 = (0 : ℤ) by decide,
    show ZMod.χ₈' 3 = (1 : ℤ) by decide,
    show ZMod.χ₈' 4 = (0 : ℤ) by decide,
    show ZMod.χ₈' 5 = (-1 : ℤ) by decide,
    show ZMod.χ₈' 6 = (0 : ℤ) by decide,
    show ZMod.χ₈' 7 = (-1 : ℤ) by decide,
    Int.cast_zero, Int.cast_one, Int.cast_neg, zero_mul, one_mul, neg_one_mul,
    h1, h3, h5, h7, pow_one, hz3, hz5, hz7]
  rw [hz]
  norm_num [Complex.sqrt_eq_real_add_ite, hs8]
  ring_nf
  norm_num [Complex.I_sq, hs8]

end DirichletCharacter
