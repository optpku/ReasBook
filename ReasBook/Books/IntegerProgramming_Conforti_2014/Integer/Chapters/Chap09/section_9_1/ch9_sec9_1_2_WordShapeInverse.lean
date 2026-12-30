/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_WordVertex

/-! Inverse of an affine coordinate matrix by solving for its columns.
The subtotal counts the arithmetic of all column solves, excluding host
tabulation, transposition, word preparation and normalization. -/

namespace FlatnessBits.WordShapeInverse
open Polynomial EncodingSize
variable {n : ℕ} (B : Columns.Shape n)

private def unitVec (j : Fin n) : Fin n → ℚ := Pi.single j 1

def run : Option (Columns.Shape n × ℕ) := do
  let (cols,t) ← FractionValue.tabulate n (fun j ↦ WordVertex.run B (unitVec j) id)
  return (Matrix.of (fun i j ↦ cols j i),t)

def cost := ∑ j, WordVertex.cost B (unitVec j) id

theorem execution (h : IsUnit B.det) :
    run B = some (Checked.shapeInverse B, cost B) := by
  have hc (j : Fin n) : WordVertex.run B (unitVec j) id =
      some ((Checked.shapeInverse B).col j, WordVertex.cost B (unitVec j) id) := by
    rw [WordVertex.execution _ _ _ (by simpa using h)]
    simp only [VertexTest.candidate,unitVec,Matrix.submatrix_id_id,Function.comp_id,
      Matrix.mulVec_single_one]
  rw [run, FractionValue.tabulate_spec _ _ _ _ hc]
  rfl

private theorem rhs_size (j : Fin n) : rationalVector (unitVec j) ≤ n * 3 := by
  have he (i : Fin n) : EncodingSize.rational (unitVec j i) ≤ 3 := by
    by_cases hi : i = j
    · rw [unitVec,hi,Pi.single_eq_same]
      decide
    · rw [unitVec,Pi.single_eq_of_ne hi]
      decide
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, rationalVector]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ he i

theorem polynomial (d : ℕ) : ∃ p : Polynomial ℕ, ∀ (B : Columns.Shape d), IsUnit B.det →
    cost B + rational_matrix_encoding_size (Checked.shapeInverse B) ≤
      p.eval (rational_matrix_encoding_size B) := by
  obtain ⟨p, hp⟩ := WordVertex.polynomial d
  obtain ⟨q, hq⟩ := rational_matrix_inverse_encoding_size_is_polynomially_bounded
  refine ⟨C d * p.comp (C d + (X + C (d * 3))) + q, ?_⟩
  intro B h
  simp only [eval_add,eval_mul,eval_C,eval_comp,eval_X,Checked.inverse_q B h]
  refine Nat.add_le_add ?_ (hq d B h)
  let s := d + (rational_matrix_encoding_size B + d * 3)
  have hc (j : Fin d) : WordVertex.cost B (unitVec j) id ≤ p.eval s :=
    (hp B (unitVec j) id).trans (evalMono p (Nat.add_le_add_left
      (Nat.add_le_add_left (rhs_size j) _) _))
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, cost, s]
    using Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hc i

end FlatnessBits.WordShapeInverse
