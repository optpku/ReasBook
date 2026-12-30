/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_BoxStream
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_BoxReduction

/-! Serialize the bounded child in the unbounded branch of Exercise 9.10.
Only the old matrix and RHS are framed by the caller. The dimension fixes
the code for the two identity blocks. No expanded array of bounds is read. -/
namespace FlatnessBits.BoxWriting
open BranchSearch.BoxReduction

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : ℤ)

def data := (List.ofFn (fun i ↦ A i)).flatMap rationals

def rows (n : ℕ) := data (stack (1 : Matrix (Fin n) (Fin n) ℚ) (-1 : Matrix (Fin n) (Fin n) ℚ))

def input := BoxStream.input m n (data A) (rationals b) (rational (r : ℚ))

def write := BoxStream.write (n + n) (rows n) (input A b r)

private theorem same (k : ℕ) (q : ℚ) :
    rationals (fun _ : Fin k ↦ q) = (List.replicate k (rational q)).flatten := by
  rw [rationals, List.ofFn_const]
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons,
      List.flatten_cons, ih]

theorem encode :
    BoxStream.output (n + n) (rows n) m n (data A) (rationals b) (rational (r : ℚ)) =
      system (matrix A) (rhs b n r) := by
  have ha : data (matrix A) = data A ++ rows n := by
    change (List.ofFn (Fin.append (fun i ↦ A i)
      (fun i ↦ (stack (1 : Matrix (Fin n) (Fin n) ℚ) (-1 : Matrix (Fin n) (Fin n) ℚ)) i))).flatMap rationals = _
    rw [List.ofFn_fin_append, List.flatMap_append]
    rfl
  have hb : rationals (rhs b n r) =
      rationals b ++ (List.replicate (n + n) (rational (r : ℚ))).flatten := by
    rw [List.replicate_add, List.flatten_append, ← same]
    simp only [rhs, rationals, List.ofFn_fin_append, List.flatMap_append]
  change _ = natural (m + (n + n)) ++ natural n ++ data (matrix A) ++ rationals (rhs b n r)
  simp only [BoxStream.output, ha, hb, List.append_assoc]

theorem linear :
    ∃ t, write A b r = some (system (matrix A) (rhs b n r), t) ∧
      t ≤ 20 * (system (matrix A) (rhs b n r)).length := by
  have h := BoxStream.execution (n + n) (rows n) m n (data A) (rationals b) (rational (r : ℚ))
    (by rw [rational_length]; omega)
  rw [encode] at h
  exact h

end FlatnessBits.BoxWriting
