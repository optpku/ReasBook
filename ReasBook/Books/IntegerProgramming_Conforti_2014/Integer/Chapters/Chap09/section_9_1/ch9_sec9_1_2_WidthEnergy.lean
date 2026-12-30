/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPoint
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordPolynomial

/-! Evaluate the squared norm for the direction of an affine image.
All occurrences of the entries, including repetitions inside powers,
contribute to the expression weight. -/
open scoped Matrix
namespace FlatnessBits.WidthEnergy
open FractionExpr FractionRows EncodingSize Polynomial
variable {n : ℕ}

def normSq (B : Columns.Shape n) (d : Fin n → ℤ) :=
  total (fun i ↦ square (dot (B.transpose i) (WordPoint.input d)))

theorem evaluates (B : Columns.Shape n) (d : Fin n → ℤ) :
    val (normSq B d) = ∑ i, ((B.transpose *ᵥ (fun j ↦ (d j : ℚ))) i)^2 := by
  simp only [normSq, total_val, square_val, dot_val]
  rfl

theorem transpose_size (B : Columns.Shape n) :
    rational_matrix_encoding_size B.transpose = rational_matrix_encoding_size B := by
  simp only [rational_matrix_encoding_size, rationalVector_eq_sum, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem exact_weight (B : Columns.Shape n) (d : Fin n → ℤ) :
    weight (normSq B d) = 4 + 2 * rational_matrix_encoding_size B +
      n * (12 + 2 * rationalVector (WordPoint.input d) + 16 * n) := by
  rw [← transpose_size B]
  simp only [normSq, total_weight, square, weight, dot_weight, rational_matrix_encoding_size,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

def size (B : Columns.Shape n) (d : Fin n → ℤ) :=
  rational_matrix_encoding_size B + integerVector d

theorem arity (d : Fin n → ℤ) : n ≤ integerVector d := by
  have h (i : Fin n) : 1 ≤ EncodingSize.integer (d i) := by
    rw [integer_eq]
    omega
  simpa only [integerVector_eq_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, Nat.mul_one] using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h i

noncomputable def envelope : Polynomial ℕ := 4 + 2*X + X*(12 + 2*(2*X) + 16*X)

theorem bound (B : Columns.Shape n) (d : Fin n → ℤ) :
    weight (normSq B d) ≤ envelope.eval (size B d) := by
  have hb : rational_matrix_encoding_size B ≤ size B d := Nat.le_add_right _ _
  have hd : integerVector d ≤ size B d := Nat.le_add_left _ _
  have hn := (arity d).trans hd
  have hx := (WordPoint.cast_size d).trans (Nat.mul_le_mul_left 2 hd)
  simp only [exact_weight, envelope, eval_add, eval_mul, eval_X, eval_ofNat]
  gcongr

end FlatnessBits.WidthEnergy
