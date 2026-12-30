/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_Ranges

/-! Bit lengths of the one-coordinate output system and its list of levels.
The row bound has fixed degree only when dimension is fixed. -/

namespace FlatnessBits.Projection
variable {m n : ℕ}

theorem rowBound_le (n m : ℕ) :
    rowBound n m + 1 ≤ (m + 1) ^ (2 ^ n) := by
  induction n generalizing m with
  | zero => simp [rowBound]
  | succ n ih =>
    rw [rowBound,pow_succ, Nat.mul_comm (2 ^ n), pow_mul]
    exact (ih _).trans (Nat.pow_le_pow_left (by nlinarith) _)

theorem fitted_length (s : System 1) (k : ℕ) (h : Fits s k) :
    rational_linear_system_encoding_size s.A s.b ≤ s.m * (2 * k) := by
  unfold rational_linear_system_encoding_size rational_matrix_encoding_size EncodingSize.rationalVector
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ _i : Fin s.m, 2 * k := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Fin.sum_univ_one, two_mul]
      exact Nat.add_le_add (h.1 i 0) (h.2 i)
    _ = _ := by simp

variable (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (d : Fin n → ℤ)

theorem projected_bits :
    (system (project A b d).A (project A b d).b).length ≤
      5 * ((m + 3) ^ (2 ^ n) *
      (2 * (2 * (4 ^ n * (rational_linear_system_encoding_size A b +
        EncodingSize.integerVector d + 4)) + 1))) + 4 := by
  have h := first_fits _ _ (graph_fits A b d)
  have hr : (project A b d).m ≤ (m + 3) ^ (2 ^ n) :=
    (project_size A b d).trans ((Nat.le_succ _).trans (rowBound_le n (m+2)))
  have hs := (size_bounds (project A b d).A (project A b d).b).2
  refine hs.trans ?_
  rw [show Nat.size 1 = 1 by decide, Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 5
    ((fitted_length (project A b d) _ h).trans (Nat.mul_le_mul_right _ hr))) 4

theorem branches_bits :
    ((branches A b d).flatMap integer).length ≤
      (branches A b d).length * (2 * bound A b d) := by
  unfold branches
  cases he : extrema A b d with
  | none => simp
  | some p =>
    rcases p with ⟨l,u⟩
    exact (Levels.payload l u).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (extrema_size A b d he)))

end FlatnessBits.Projection
