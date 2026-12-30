/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CramerIdentity
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_DetExpr
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordInner

/-! Inner inclusion without computing an inverse. Multiplication by the
square of the determinant preserves the direction of the inequality for
either orientation of a nonsingular input matrix. -/

open scoped Matrix
namespace FlatnessBits.DetInner
open FractionExpr FractionRows
variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
  (D : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ)

def gap (i : Fin m) : Expr :=
  .sub (.mul (square (slack A b a i)) (square (DetExpr.expr D)))
    (total fun j ↦ square (DetExpr.expr (D.transpose.updateCol j (A i))))

def rows : List Expr :=
  (List.finRange m).flatMap fun i ↦ [slack A b a i, gap A b D a i]

theorem length : (rows A b D a).length = m * 2 := by
  simp [rows, List.length_flatMap]

theorem gap_iff (h : IsUnit D.det) (i : Fin m) :
    0 ≤ val (gap A b D a i) ↔
      ((A * Checked.shapeInverse D) i ⬝ᵥ (A * Checked.shapeInverse D) i) ≤
        (b - A *ᵥ a) i ^ 2 := by
  have he (j : Fin n) : (D.transpose.updateCol j (A i)).det =
      (A * Checked.shapeInverse D) i j * D.det := by
    rw [← CramerIdentity.transposed D _ j h]
    rfl
  rw [gap, val, val, square_val, square_val, slack_val, DetExpr.expr_val, total_val, sub_nonneg]
  simp only [square_val, DetExpr.expr_val, he, mul_pow, ← Finset.sum_mul]
  rw [mul_le_mul_iff_left₀ (sq_pos_of_ne_zero h.ne_zero)]
  simp only [dotProduct, sq]

theorem rows_spec (h : IsUnit D.det) :
    (rows A b D a).all (fun e ↦ decide (0 ≤ val e)) = true ↔
      InnerTest.check A b D a = true := by
  simp [rows, List.all_eq_true, slack_val, gap_iff A b D a h, InnerTest.check, h.ne_zero]

open Polynomial in
theorem polynomial (n : ℕ) : ∃ p : Polynomial ℕ, ∀ {m : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (D : Matrix (Fin n) (Fin n) ℚ) (a : Fin n → ℚ),
    ∀ e ∈ rows A b D a, weight e ≤ p.eval (n + rational_linear_system_encoding_size A b +
      rational_linear_system_encoding_size D a) := by
  obtain ⟨p,hp⟩ := DetExpr.polynomial n
  refine ⟨C 2 * (C 9 * X + C 8) + C 2 * p + C 12 + C n * (C 2 * p + C 4), ?_⟩
  intro m A b D a e he
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
  let s := n + rational_linear_system_encoding_size A b + rational_linear_system_encoding_size D a
  have hs : weight (slack A b a i) ≤ 9*s + 8 := by
    apply (slack_weight A b a i).trans
    unfold s rational_linear_system_encoding_size
    omega
  have hd : weight (DetExpr.expr D) ≤ p.eval s := by
    apply (hp _).trans
    apply evalMono
    unfold s rational_linear_system_encoding_size
    omega
  have ht : rational_matrix_encoding_size D.transpose = rational_matrix_encoding_size D := by
    simp only [rational_matrix_encoding_size, EncodingSize.rationalVector_eq_sum, Matrix.transpose_apply]
    exact Finset.sum_comm
  have ha : EncodingSize.rationalVector (A i) ≤ rational_matrix_encoding_size A :=
    Finset.single_le_sum (f := fun k ↦ EncodingSize.rationalVector (A k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  let f (j : Fin n) := square (DetExpr.expr (D.transpose.updateCol j (A i)))
  have hf (j : Fin n) : weight (f j) + 2 ≤ 2*p.eval s + 4 := by
    have hh : weight (DetExpr.expr (D.transpose.updateCol j (A i))) ≤ p.eval s := by
      apply (hp _).trans
      apply evalMono
      apply (CramerIdentity.update_size _ _ _).trans
      rw [ht]
      unfold s rational_linear_system_encoding_size
      omega
    simp only [f, square, weight]
    omega
  have hb : (∑ j, (weight (f j) + 2)) ≤ n * (2*p.eval s + 4) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hf j
  simp only [eval_add, eval_mul, eval_X, eval_C]
  change weight e ≤ 2*(9*s+8) + 2*p.eval s + 12 + n * (2*p.eval s + 4)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl|rfl
  · omega
  · change weight (.sub (.mul (square (slack A b a i)) (square (DetExpr.expr D)))
        (total f)) ≤ _
    rw [weight, weight, square, square, weight, weight, total_weight]
    omega

end FlatnessBits.DetInner
