/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionRows

/-! First-row expansion of a rational determinant as an arithmetic expression.
The bound is polynomial in the entry lengths for each fixed dimension. -/

namespace FlatnessBits.DetExpr
open FractionExpr FractionRows Polynomial

def expr : {n : ℕ} → Matrix (Fin n) (Fin n) ℚ → Expr
  | 0, _ => .lit 1
  | n + 1, C => total (fun j : Fin (n + 1) ↦
      .mul (.mul (.lit ((-1 : ℚ) ^ j.val)) (.lit (C 0 j)))
        (expr (C.submatrix Fin.succ j.succAbove)))

theorem expr_val {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) : val (expr C) = C.det := by
  induction n with
  | zero => simp [expr, val]
  | succ n ih =>
    rw [expr, total_val, Matrix.det_succ_row_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [val, ih]

private theorem sign_size (j : ℕ) : EncodingSize.rational ((-1 : ℚ) ^ j) = 3 := by
  rcases neg_one_pow_eq_or ℚ j with h | h <;> rw [h] <;> decide

/-- The same upper bound on individual entries is inherited by each minor. -/
theorem entry_bound (n : ℕ) :
    ∃ p : Polynomial ℕ, ∀ (A : Matrix (Fin n) (Fin n) ℚ) (s : ℕ),
      (∀ i j, EncodingSize.rational (A i j) ≤ s) → weight (expr A) ≤ p.eval s := by
  induction n with
  | zero =>
    refine ⟨C 5, fun A s _ ↦ ?_⟩
    rw [expr, eval_C]
    decide
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨C 4 + C (n+1) * (X + p + C 13), fun A s hs ↦ ?_⟩
    rw [expr, total_weight]
    simp only [eval_add, eval_C, eval_mul, eval_X]
    apply Nat.add_le_add_left
    rw [show (n+1) * (s + p.eval s + 13) = ∑ _ : Fin (n+1), (s + p.eval s + 13) by simp]
    apply Finset.sum_le_sum
    intro j _
    have h := hp (A.submatrix Fin.succ j.succAbove) s fun i k ↦ hs i.succ (j.succAbove k)
    have := hs 0 j
    simp only [weight, sign_size]
    omega

theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ C : Matrix (Fin n) (Fin n) ℚ,
    weight (expr C) ≤ p.eval (rational_matrix_encoding_size C) := by
  obtain ⟨p, hp⟩ := entry_bound n
  refine ⟨p, fun C ↦ hp C _ fun i j ↦ ?_⟩
  have h : EncodingSize.rationalVector (C i) ≤ rational_matrix_encoding_size C :=
    Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (C k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  exact (Finset.single_le_sum (f := fun k ↦ EncodingSize.rational (C i k))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans h

end FlatnessBits.DetExpr
