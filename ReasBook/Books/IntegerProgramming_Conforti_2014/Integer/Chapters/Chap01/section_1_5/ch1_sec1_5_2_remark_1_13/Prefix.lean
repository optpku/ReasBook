/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_5.ch1_sec1_5_2_remark_1_13.Completion

/-! Uniform size bounds at row boundaries in the textbook construction.
Each prefix is allowed its own change of basis. No time bound for finding
these changes, or for decomposing them into elementary matrices, follows
from this statement alone. -/
namespace GeneralHermite
open EncodingSize Matrix Polynomial Finset
open ChapterOneCheck ChapterOneCheck.LP
variable {m n : ℕ}

lemma product_bits (A : Mat m n) (B : Mat n n) :
    rationalMatrix (A*B) ≤ m * (n * (2*(rationalMatrix A+rationalMatrix B)+3)) := by
  have col (j) : rationalVector (Bᵀ j) ≤ rationalMatrix B :=
    sum_le_sum fun i _ => entry (B i) j
  have e (i j) : rational ((A*B) i j) ≤ 2*(rationalMatrix A+rationalMatrix B)+3 := by
    have h := QueryBits.dot_size_le (A i) (Bᵀ j)
    rw [QueryBits.dot_eq] at h
    exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (ChapterOneCheck.row A i) (col j))) le_rfl)
  rw [rationalMatrix_eq_sum_entries]
  calc
    _ ≤ ∑ _ : Fin m, ∑ _ : Fin n, (2*(rationalMatrix A+rationalMatrix B)+3) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => e i j
    _ = _ := by simp

/-- The unprocessed rows of A U are included in the bound. -/
theorem bounded_prefixes :
    ∃ p : Polynomial ℕ, ∀ {m n : ℕ} (A : Mat m n), A.rank = m →
      (m = 0 ∧ A.IsColumnHermiteNormalForm) ∨
      (∀ {k : ℕ} (f : Fin k ↪ Fin m),
        ∃ U V : ZMat n, U*V = 1 ∧ V*U = 1 ∧
          ((A * image U).submatrix f id).IsColumnHermiteNormalForm ∧
          rationalMatrix (image U) + rationalMatrix (image V) +
            rationalMatrix (A * image U) ≤ p.eval (rationalMatrix A)) := by
  obtain ⟨p,hp⟩ := rectangular_changes
  let q := p.comp (X+X*(3*X))
  refine ⟨q+q+X*(X*(2*(X+q)+3)),?_⟩
  intro m n A ha
  by_cases hm : m = 0
  · subst m
    exact .inl ⟨rfl,Matrix.isColumnHermiteNormalForm_finZero A⟩
  right
  intro k f
  have hr : LinearIndependent ℚ A.row := by
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    simpa [Matrix.rank_eq_finrank_span_row] using ha.symm
  have hi : LinearIndependent ℚ (A.submatrix f id).row := by
    simpa [Matrix.row, Matrix.submatrix,Function.comp_def] using hr.comp f f.injective
  have hsub : (A.submatrix f id).rank = k := by simpa using hi.rank_matrix
  let s := rationalMatrix A
  have hn : n ≤ s := (dimension _).trans (ChapterOneCheck.row A ⟨0,Nat.pos_of_ne_zero hm⟩)
  have hms : m ≤ s := (ha ▸ Matrix.rank_le_width A : m ≤ n).trans hn
  have hsmall : rationalMatrix (A.submatrix f id) ≤ s := by
    change (∑ i, rationalVector (A (f i))) ≤ ∑ i, rationalVector (A i)
    rw [← sum_map (f := fun i => rationalVector (A i)) univ f]
    exact sum_le_sum_of_subset (subset_univ _)
  have hbound : rationalMatrix (A.submatrix f id) + (n-k)*(3*n) ≤ s+s*(3*s) :=
    Nat.add_le_add hsmall (Nat.mul_le_mul ((Nat.sub_le _ _).trans hn) (Nat.mul_le_mul_left _ hn))
  obtain ⟨U,V,hu,hv,hh,hs,ht⟩ := hp _ hsub (by omega) hbound
  refine ⟨U,V,hu,hv,hh,?_⟩
  simp only [q,eval_comp,eval_add,eval_mul,eval_X,eval_ofNat]
  exact Nat.add_le_add (Nat.add_le_add hs ht)
    ((product_bits _ _).trans (Nat.mul_le_mul hms (Nat.mul_le_mul hn
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.add_le_add le_rfl hs)) le_rfl))))

end GeneralHermite
