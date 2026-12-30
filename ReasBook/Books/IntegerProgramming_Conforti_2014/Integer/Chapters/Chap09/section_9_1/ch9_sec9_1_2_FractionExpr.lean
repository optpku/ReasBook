/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BitRestore

/-! Integer arithmetic on unreduced fractions for rational expressions. -/

namespace FlatnessBits.FractionExpr

inductive Expr where
  | lit (q : ℚ)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)

def val : Expr → ℚ
  | .lit q => q
  | .add x y => val x + val y
  | .sub x y => val x - val y
  | .mul x y => val x * val y

def den : Expr → ℤ
  | .lit q => q.den
  | .add x y | .sub x y | .mul x y => den x * den y

def num : Expr → ℤ
  | .lit q => q.num
  | .add x y => num x * den y + num y * den x
  | .sub x y => num x * den y + (num y * den x) * (-1)
  | .mul x y => num x * num y

def weight : Expr → ℕ
  | .lit q => EncodingSize.rational q + 2
  | .add x y | .sub x y | .mul x y => weight x + weight y + 2

theorem den_pos (e : Expr) : 0 < den e := by
  induction e with
  | lit q => rw [den]; exact_mod_cast q.den_pos
  | add _ _ hx hy | sub _ _ hx hy | mul _ _ hx hy => exact mul_pos hx hy

theorem value (e : Expr) : Rat.divInt (num e) (den e) = val e := by
  induction e with
  | lit q => exact Rat.num_divInt_den q
  | add x y hx hy =>
    rw [val, ← hx, ← hy, Rat.divInt_add_divInt _ _ (den_pos x).ne' (den_pos y).ne']
    rfl
  | sub x y hx hy =>
    rw [val, ← hx, ← hy, Rat.divInt_sub_divInt _ _ (den_pos x).ne' (den_pos y).ne']
    simp only [num, den, sub_eq_add_neg, mul_neg_one]
  | mul x y hx hy =>
    rw [val, ← hx, ← hy, Rat.divInt_mul_divInt]
    rfl

open EncodingSize RestoreSize

/-- Addition needs at most one bit beyond the larger signed operand. -/
theorem integer_add_max (x y : ℤ) :
    EncodingSize.integer (x + y) ≤ max (EncodingSize.integer x) (EncodingSize.integer y) + 1 := by
  let s := max x.natAbs.size y.natAbs.size
  have hx : x.natAbs < 2 ^ s := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hy : y.natAbs < 2 ^ s := (Nat.lt_size_self _).trans_le
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h : (x + y).natAbs.size ≤ s + 1 := by
    rw [Nat.size_le, pow_succ]
    exact (Int.natAbs_add_le x y).trans_lt (by omega)
  simp only [integer_eq]
  unfold s at h
  omega

/-- One common word width suffices for both unreduced components. -/
theorem fits (e : Expr) : EncodingSize.integer (num e) ≤ weight e ∧ EncodingSize.integer (den e) ≤ weight e := by
  induction e with
  | lit q =>
    simp only [num, den, weight, integer_eq, rational_eq, Int.natAbs_natCast]
    omega
  | add x y hx hy =>
    simp only [num, den, weight]
    constructor
    · apply (integer_add_max _ _).trans
      have := integer_mul (num x) (den y)
      have := integer_mul (num y) (den x)
      omega
    · exact (integer_mul _ _).trans (by omega)
  | sub x y hx hy =>
    simp only [num, den, weight, mul_neg_one]
    constructor
    · apply (integer_add_max _ _).trans
      rw [show EncodingSize.integer (-(num y * den x)) = EncodingSize.integer (num y * den x) by simp [integer_eq]]
      have := integer_mul (num x) (den y)
      have := integer_mul (num y) (den x)
      omega
    · exact (integer_mul _ _).trans (by omega)
  | mul x y hx hy =>
    simp only [num, den, weight]
    constructor <;> exact (integer_mul _ _).trans (by omega)

end FlatnessBits.FractionExpr
