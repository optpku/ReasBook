/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FractionRows
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_9

/-! Encoding length of a candidate from a nonsingular row selection. -/

namespace FlatnessBits.VertexLength
open EncodingSize FractionExpr FractionRows Polynomial
open scoped Matrix
variable {m n : ℕ}

/-- Reducing the expression fraction cannot increase either absolute
component. The expression bound controls their combined encoding. -/
theorem reduced_size (e : Expr) : EncodingSize.rational (val e) ≤ 2 * weight e := by
  have hv := value e
  have hf := fits e
  let a := (val e).num
  let b := (val e).den
  obtain ⟨k, hk, hn, hd⟩ := Rat.divInt_num_den (n' := a) (d' := b)
    (z' := (val e).den_nz) (c := (val e).reduced) (den_pos e).ne' hv
  have hp := Int.natAbs_pos.mpr hk
  have ha : a.natAbs ≤ (num e).natAbs := by
    rw [hn, Int.natAbs_mul]
    exact Nat.le_mul_of_pos_right _ hp
  have hb' : b ≤ (den e).natAbs := by
    rw [hd, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_mul_of_pos_right _ hp
  have := Nat.size_le_size ha
  have := Nat.size_le_size hb'
  simp only [integer_eq] at hf
  change a.natAbs.size + b.size + 1 ≤ _
  omega

theorem dot_size (u v : Fin n → ℚ) :
    EncodingSize.rational (u ⬝ᵥ v) ≤ 2 * (4 + rationalVector u + rationalVector v + 8*n) := by
  rw [← dot_val, ← dot_weight]
  exact reduced_size _

private theorem sum_bound (f : Fin n → ℕ) {s t : ℕ} (hn : n ≤ s)
    (h : ∀ i, f i ≤ t) : ∑ i, f i ≤ s * t := by
  calc
    _ ≤ ∑ _ : Fin n, t := Finset.sum_le_sum (fun i _ ↦ h i)
    _ = n * t := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hn

private theorem row (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    rationalVector (A i) ≤ rational_matrix_encoding_size A :=
  Finset.single_le_sum (f := fun j ↦ rationalVector (A j))
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- A single polynomial works in every dimension. The input to this
polynomial includes the number of columns, even for empty systems. -/
theorem polynomial : ∃ p : Polynomial ℕ, ∀ {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) (r : Fin n → Fin m),
    IsUnit (A.submatrix r id).det →
      rationalVector (VertexTest.candidate A b r) ≤
        p.eval (n + rational_linear_system_encoding_size A b) := by
  obtain ⟨q, hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  refine ⟨X * (C 2 * (C 4 + q.comp (X * X) + X * X + C 8 * X)), ?_⟩
  intro m n A b r hdet
  let s := n + rational_linear_system_encoding_size A b
  have hn : n ≤ s := Nat.le_add_right _ _
  have hA : rational_matrix_encoding_size A ≤ s :=
    (Nat.le_add_right _ (rationalVector b)).trans (Nat.le_add_left _ _)
  have hb : rationalVector b ≤ s :=
    (Nat.le_add_left _ (rational_matrix_encoding_size A)).trans (Nat.le_add_left _ _)
  have hD : rational_matrix_encoding_size (A.submatrix r id) ≤ s * s :=
    sum_bound (fun i ↦ rationalVector (A (r i))) hn fun i ↦ (row A (r i)).trans hA
  have hc : rationalVector (b ∘ r) ≤ s * s := by
    apply sum_bound (fun i ↦ EncodingSize.rational (b (r i))) hn
    intro i
    exact (Finset.single_le_sum (f := fun j ↦ EncodingSize.rational (b j))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (r i))).trans hb
  have hi := (hq n _ hdet).trans (evalMono q hD)
  rw [VertexTest.candidate, Checked.inverse_q _ hdet]
  simp only [eval_mul, eval_add, eval_X, eval_C, eval_comp]
  apply sum_bound _ hn
  intro i
  apply (dot_size ((A.submatrix r id)⁻¹ i) (b ∘ r)).trans
  have hr := (row (A.submatrix r id)⁻¹ i).trans hi
  change 2 * _ ≤ 2 * (4 + q.eval (s * s) + s * s + 8 * s)
  omega

end FlatnessBits.VertexLength
