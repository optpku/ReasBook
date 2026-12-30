/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_VertexTest
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_InnerTest

/-! Cramer's identities for the coordinates used in the vertex and
inner ellipsoid tests, with the input size of each replacement matrix. -/

open scoped Matrix
namespace FlatnessBits.CramerIdentity

variable {n : ℕ}

theorem entry (D : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) (j : Fin n)
    (h : IsUnit D.det) :
    (Checked.shapeInverse D *ᵥ y) j * D.det = (D.updateCol j y).det := by
  rw [Checked.inverse_q D h, mul_comm, ← Matrix.cramer_apply,
    ← Matrix.det_smul_inv_mulVec_eq_cramer D y h, Pi.smul_apply, smul_eq_mul]

theorem transposed (D : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ) (j : Fin n)
    (h : IsUnit D.det) :
    (u ᵥ* Checked.shapeInverse D) j * D.det = (D.transpose.updateCol j u).det := by
  rw [Checked.inverse_q D h, mul_comm, ← Matrix.cramer_apply,
    ← Matrix.det_smul_inv_vecMul_eq_cramer_transpose D u h, Pi.smul_apply, smul_eq_mul]

theorem update_size (D : Matrix (Fin n) (Fin n) ℚ) (y : Fin n → ℚ) (j : Fin n) :
    rational_matrix_encoding_size (D.updateCol j y) ≤
      rational_matrix_encoding_size D + EncodingSize.rationalVector y := by
  simp only [rational_matrix_encoding_size, EncodingSize.rationalVector_eq_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h (k : Fin n) :
      EncodingSize.rational (D.updateCol j y i k) ≤
        EncodingSize.rational (D i k) + (if k = j then EncodingSize.rational (y i) else 0) := by
    by_cases he : k = j
    · subst k
      rw [Matrix.updateCol_self, if_pos rfl]
      exact Nat.le_add_left _ _
    · rw [Matrix.updateCol_ne he, if_neg he, Nat.add_zero]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] using
    (Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ h k)

end FlatnessBits.CramerIdentity
