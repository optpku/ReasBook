/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_4_Elimination
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList

/-!
# Remark 14.6.5: column-by-column Gaussian elimination

This file records the provisional loop invariant of Fig. 14.1. The working matrix is copied
from the input `A`, the columns are processed from left to right, and the pivot counter `r`
records the length of the pivot sequence found so far. Each `stepColumn` searches below
row `r`, leaves the matrix unchanged when the column has no nonzero entry there, and
otherwise advances `r`, swaps the pivot into row `r`, scales it to `1`, and clears the rest
of the column.

The source's `1`-based row `r + 1` is the row index `r` below; `search` tests the rows strictly
below this index. The final reduced-row-echelon output is owned upstream by the completed run
`Matrix.GaussianElimination.rref`, not asserted here for an arbitrary number of processed columns.
-/

open Matrix

public section

namespace Matrix.GaussianElimination

universe u

variable {F : Type u} [Field F]

/-- Remark 14.6.5: the state of the working matrix after the column loop has processed the first
`j` columns. It consists of the working matrix `B`, the pivot counter `r` (the length of the pivot
sequence found so far), and the elementary row operations recorded in order. Processing starts from
the copy `B = A`, with `r = 0` and no operations, and each further column is processed by
`stepColumn`, which searches the rows `B(r + 1, j), …, B(m, j)`, i.e. the rows with index strictly
greater than `r`. -/
noncomputable def loopState {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (j : ℕ) :
    Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F) :=
  runAux j A 0 (Nat.zero_le _) []

/-- Remark 14.6.5: the state `loopState A j` is exactly the state produced by the column loop
`runAux j` from the copy `B = A` of the input, with pivot counter `r = 0` and no operations
performed. -/
theorem loopState_mk {m n j : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    loopState A j = runAux j A 0 (Nat.zero_le _) [] := sorry

/-- Remark 14.6.5: processing columns left to right advances the pivot counter at most once per
column, so after `j` columns the counter is at most `j`; it is moreover at most `m`, the number of
rows, by the upstream bound `runAux_le`. -/
theorem loopState_pivot_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (j : ℕ) :
    (loopState A j).2.1 ≤ j ∧ (loopState A j).2.1 ≤ m := sorry

/-- Remark 14.6.5: if the search among the rows `B(r + 1, j), …, B(m, j)` finds no nonzero entry,
processing column `j` leaves the working matrix, the pivot counter, and the operation list
unchanged, so the first `j + 1` columns remain as they were. -/
theorem stepColumn_noPivot {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (ops : List (ElementaryRowOp (Fin m) F))
    (h : search B r j = none) : stepColumn B r hr j ops = (B, r, ops) := sorry

/-- Remark 14.6.5: when the search finds a nonzero pivot `B ℓ j` with `r < m`, steps 8–13
advance the pivot counter from `r` to `r + 1` and put column `j` in reduced row echelon form at
the new pivot row: row `r` of the result, corresponding to the source's row `r + 1`, has entry
`1` incolumn `j`, and every other entry of column `j` is cleared. -/
theorem stepColumn_pivot {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (ops : List (ElementaryRowOp (Fin m) F)) (ℓ : Fin m)
    (h : search B r j = some ℓ) (hℓ : B ℓ j ≠ 0) (hr' : r < m) :
    (stepColumn B r hr j ops).2.1 = r + 1 ∧
      (stepColumn B r hr j ops).1 ⟨r, hr'⟩ j = 1 ∧
      ∀ i : Fin m, i ≠ ⟨r, hr'⟩ → (stepColumn B r hr j ops).1 i j = 0 := sorry

/-- Remark 14.6.5: the loop state after `n` columns records elementary row operations that take the
copy `A` of the input to the final working matrix. -/
theorem loopState_final_fold {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    (loopState A n).2.2.foldl (fun C op ↦ op.act C) A = (loopState A n).1 := sorry


/-- The prefix of processed columns is in reduced row echelon form. -/
theorem loopState_reduced_prefix {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (j : ℕ)
    (hj : j ≤ n) :
    Ch14.IsReducedRowEchelon ((loopState A j).1.submatrix id (Fin.castLE hj)) := by sorry

end Matrix.GaussianElimination

end
