/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionRows

/-! The rational threshold for the fourth-power comparison in Remark 9.9.
Use just the literals 0, 1 and 2, counting all four copies of the dimension. -/
namespace FlatnessBits.WidthThreshold
open FractionExpr Polynomial

def count : ℕ → Expr
  | 0 => .lit 0
  | n + 1 => .add (count n) (.lit 1)

def doublePow : ℕ → Expr
  | 0 => .lit 1
  | k + 1 => .mul (doublePow k) (.lit 2)

def rhs (n : ℕ) : Expr :=
  .mul (FractionRows.square (FractionRows.square (count n))) (doublePow (n * (n - 1)))

theorem count_value (n : ℕ) : val (count n) = (n : ℚ) := by
  induction n with
  | zero => simp [count, val]
  | succ n ih => rw [count, val, ih, val, Nat.cast_succ]

theorem doublePow_value (k : ℕ) : val (doublePow k) = (2 : ℚ) ^ k := by
  induction k with
  | zero => simp [doublePow, val]
  | succ k ih => rw [doublePow, val, ih, val, pow_succ]

theorem exact_value (n : ℕ) : val (rhs n) = (n : ℚ) ^ 4 * 2 ^ (n * (n - 1)) := by
  rw [rhs, val, FractionRows.square_val, FractionRows.square_val, count_value,
    doublePow_value, ← pow_mul]

theorem count_weight (n : ℕ) : weight (count n) = 4 + 7 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [count, weight, ih, show weight (.lit 1) = 5 by decide]
    omega

theorem doublePow_weight (k : ℕ) : weight (doublePow k) = 5 + 8 * k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [doublePow, weight, ih, show weight (.lit 2) = 6 by decide]
    omega

theorem exact_weight (n : ℕ) : weight (rhs n) = 29 + 28 * n + 8 * (n * (n - 1)) := by
  unfold rhs FractionRows.square
  rw [weight, weight, weight, count_weight, doublePow_weight]
  omega

theorem bound : ∃ p : Polynomial ℕ, ∀ n, weight (rhs n) ≤ p.eval n := by
  refine ⟨29 + 28 * X + 8 * (X * X), ?_⟩
  intro n
  simp only [exact_weight, eval_add, eval_mul, eval_X, eval_ofNat]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 8
    (Nat.mul_le_mul_left n (Nat.sub_le n 1))) _

end FlatnessBits.WidthThreshold
