/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Cut
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ReducedSize

/-! Equation (9.9). Encoding lengths of the data retained on a divisible
layer, of the child system, and of a lifted witness. -/

namespace FlatnessBits.BranchSearch.Cut
open EncodingSize

variable {m n : ℕ} (c : Cut n) (j : ℤ) {s : ℕ}
  (ht : ∀ i k, EncodingSize.integer (c.T i k) ≤ s) (hd : coefficientGcd c.d ∣ j)

include hd in
theorem quotient_size : EncodingSize.integer (j / coefficientGcd c.d) ≤ EncodingSize.integer j := by
  rw [EncodingSize.integer_eq, EncodingSize.integer_eq, Int.natAbs_ediv_of_dvd hd]
  have h := Nat.size_le_size (Nat.div_le_self j.natAbs (coefficientGcd c.d).natAbs)
  omega

include ht hd in
theorem origin_entry_size (i : Fin (n + 1)) :
    EncodingSize.integer (c.origin j i) ≤ EncodingSize.integer j + s := by
  exact (RestoreSize.integer_mul (j / coefficientGcd c.d) (c.T i 0)).trans
    (Nat.add_le_add (c.quotient_size j hd) (ht i 0))

include ht hd in
theorem retained_size :
    RestoreSize.matrixSize c.D + EncodingSize.integerVector (c.origin j) ≤
      (n + 1) * (n * s + (EncodingSize.integer j + s)) := by
  rw [RestoreSize.matrixSize, integerVector_eq_sum (c.origin j), ← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin (n + 1), (n * s + (EncodingSize.integer j + s)) := by
      refine Finset.sum_le_sum fun i _ ↦ Nat.add_le_add ?_ (c.origin_entry_size j ht hd i)
      rw [integerVector_eq_sum]
      calc
        _ ≤ ∑ _k : Fin n, s := Finset.sum_le_sum fun k _ ↦ ht i k.succ
        _ = n * s := by simp
    _ = _ := by simp

include ht hd in
theorem child_size (A : Matrix (Fin m) (Fin (n + 1)) ℚ) (b : Fin m → ℚ) :
    let r := rational_linear_system_encoding_size A b +
      (n + 1) * (n * s + (EncodingSize.integer j + s))
    rational_linear_system_encoding_size (c.childA A) (c.childb A b j) ≤ 4 * r ^ 2 + 8 * r := by
  intro r
  have h : ReducedSize.inputSize A b c.D (c.origin j) ≤ r := by
    rw [ReducedSize.inputSize, Nat.add_assoc]
    exact Nat.add_le_add_left (c.retained_size j ht hd) _
  exact (ReducedSize.reduced_size A b c.D (c.origin j)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)) (Nat.mul_le_mul_left _ h))

include ht hd in
theorem lift_size (y : Fin n → ℤ) :
    integerVector (restore c.D (c.origin j) y) ≤
      ((n + 1) * (n * s + (EncodingSize.integer j + s)) + integerVector y)^2 := by
  exact (RestoreSize.restore_size c.D (c.origin j) y).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (c.retained_size j ht hd) _) _)

end FlatnessBits.BranchSearch.Cut
