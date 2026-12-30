/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_7.ch1_sec1_7_exercise_1_9
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_theorem_9_7.Algorithm
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_remark_9_9.Checked
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_5.ch9_sec9_5_exercise_9_10_ReducedSize

/-! Encoding lengths for the matrix defining the inner ellipsoid and its
rational inverse. These bounds concern the data, independent of how long
it takes to construct the inverse. -/

namespace FlatnessBits.InnerLength
open FlatnessGeometry

theorem scaled_entry (n : ℕ) (x : ℚ) :
    EncodingSize.rational (((n : ℚ) + 1) * x) ≤
      2 * EncodingSize.rational x + (2 * (n+1) + 1) := by
  have h := ReducedSize.height_mul_int x (↑(n+1 : ℕ))
  rw [EncodingSize.integer_eq, Int.natAbs_natCast, Int.cast_natCast, Nat.cast_add,
    Nat.cast_one, mul_comm x] at h
  have hs : (n+1).size ≤ n+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold ReducedSize.height at h
  rw [EncodingSize.rational_eq (((n : ℚ) + 1) * x)]
  omega

theorem scaled {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) :
    rational_matrix_encoding_size (innerMatrix C) ≤
      2 * rational_matrix_encoding_size C + n * (n * (2 * (n+1) + 1)) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ scaled_entry n (C i j)
  simp only [innerMatrix, rational_matrix_encoding_size, EncodingSize.rationalVector_eq_sum,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h ⊢
  convert h using 1
  ring

theorem polynomial : ∃ p : Polynomial ℕ, ∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℚ),
    IsUnit C.det →
    rational_matrix_encoding_size (Checked.shapeInverse (innerMatrix C)) ≤
      p.eval (n + rational_matrix_encoding_size C) := by
  obtain ⟨p,hp⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  let X := Polynomial.X (R := ℕ)
  refine ⟨p.comp (2 * X + X * (X * (2 * (X+1) + 1))), ?_⟩
  intro n C hc
  have hi := innerMatrix_nonsingular hc
  rw [Checked.inverse_q _ hi, Polynomial.eval_comp]
  apply (hp n _ hi).trans
  apply evalMono
  apply (scaled C).trans
  simp only [X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  gcongr <;> omega

end FlatnessBits.InnerLength
