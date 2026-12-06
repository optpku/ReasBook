/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_4_Elimination
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_6_RowOpColumns

open Matrix

/-! Gaussian elimination leaves each completed column unchanged. -/

public section

namespace Matrix.GaussianElimination

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Remark 14.6.6 (1): a column `j < n` in which the pivot search below the current pivot row `r`
finds no nonzero entry performs no operation, so the working matrix is left unchanged and no
completed value is altered. -/
theorem stepColumn_eq_self_of_search_none (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (hsearch : search B r j = none)
    (ops : List (ElementaryRowOp (Fin m) F)) :
    (stepColumn B r hr j ops).1 = B := sorry

/-- Remark 14.6.6 (2): when the pivot search in column `j` selects the row `ℓ`, the column step
replaces the working matrix by the clearing step `eliminate B r hj j ℓ h`, where `h` records the
nonzero pivot entry found by the search. -/
theorem stepColumn_eq_eliminate_of_search (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (ℓ : Fin m) (hrm : r < m) (hsearch : search B r j = some ℓ)
    (h : B ℓ j ≠ 0) (ops : List (ElementaryRowOp (Fin m) F)) :
    (stepColumn B r hr j ops).1 = eliminate B r hrm j ℓ h := sorry

/-- An unprocessed row vanishes in the completed columns. Thus every row operation
in the next column step preserves the completed entries, including in earlier pivot rows. -/
theorem stepColumn_agreesOnCompletedColumns (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (ops : List (ElementaryRowOp (Fin m) F))
    (hz : ∀ (i : Fin m), r ≤ i.val → ∀ k : Fin n, k < j → B i k = 0) :
    ∀ (i : Fin m) (k : Fin n), k < j → (stepColumn B r hr j ops).1 i k = B i k := by sorry

theorem runAux_eq_on_completed (A : Matrix (Fin m) (Fin n) F) {j k : ℕ} (hjk : j ≤ k)
    (hkn : k ≤ n) (i : Fin m) (b : Fin n) (hb : b.val < j) :
    (runAux k A 0 (Nat.zero_le _) []).1 i b =
      (runAux j A 0 (Nat.zero_le _) []).1 i b := by sorry

theorem rref_eq_on_completed (A : Matrix (Fin m) (Fin n) F) {j : ℕ} (hj : j ≤ n)
    (i : Fin m) (b : Fin n) (hb : b.val < j) :
    rrefB A i b = (runAux j A 0 (Nat.zero_le _) []).1 i b := by sorry

end Matrix.GaussianElimination

end
