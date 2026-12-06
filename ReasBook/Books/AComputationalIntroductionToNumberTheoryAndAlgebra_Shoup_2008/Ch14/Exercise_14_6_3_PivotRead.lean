/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_Uniqueness

/-!
# Reading the pivot sequence off a matrix in reduced row echelon form

The pivot sequence of a matrix `B : Matrix (Fin m) (Fin n) F` in reduced row echelon form
(source, §14.4) is uniquely determined, but `Ch14.IsReducedRowEchelon` only asserts its
existence. This module owns the concrete, decisive read-off procedure: scan the columns of `B`
from left to right with a row cursor, and record a column exactly when the cursor row's entry in
it is `1`. The resulting list `Ch14.readPivotList B` is defined for every matrix, carries no
existential witness, and is proved (as statement debt) to be the pivot sequence when `B` is in
reduced row echelon form.

The scan tests at most a single entry per column, so reading the pivot sequence of a fixed
`m × n` matrix performs at most `n` tests in the field: this is the `O(n)` bound of
Exercise 14.6.3, recorded as the concrete cost datum `Ch14.pivotReadCost B`, which is a
function of the algorithm's data `B` (not an abstract model), together with its exact value
and its linear bound.
-/

public section

namespace Ch14

universe u

/-- The column indices `0, 1, …, n - 1` in increasing order, the order in which the pivot read-off
scans the columns. -/
def increasingColumns (n : ℕ) : List ℕ := List.finRange n

/-- One column step of the pivot read-off: with row cursor `i` and pivots collected so far, look
at column `j`; if the cursor row is still in range and `B i j = 1`, record `j` and advance the
cursor by one, otherwise leave both unchanged (in particular, a column already containing a pivot
above the cursor is skipped, so the pivots are strictly increasing). Only the entry `B i j` is
tested in the field. -/
def pivotStep {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) (i : ℕ) (j : ℕ) (acc : ℕ × List ℕ) : ℕ × List ℕ :=
  if hi : i < m then
    if hj : j < n then
      if B ⟨i, hi⟩ ⟨j, hj⟩ = 1 then ⟨i + 1, j :: acc.2⟩ else acc
    else acc
  else acc

/-- The sequence of pivot columns of an `m × n` matrix over a field, read off directly: scan the
columns `0, …, n - 1` from left to right, recording each column whose entry in the current cursor
row is `1` and then moving the cursor down one row. Defined on every matrix; when the matrix is in
reduced row echelon form this is its pivot sequence (see
`Ch14.readPivotList_isPivotList`), in the `0`-based `List ℕ` convention of `Ch14.IsPivotList`. -/
def readPivotList {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) : List ℕ :=
  ((increasingColumns n).foldl (fun (st : ℕ × List ℕ) (j : ℕ) ↦ pivotStep B st.1 j st)
      (0, [])).2.reverse

/-- Number of operations in the field `F` performed by the pivot read-off on the matrix `B`: two
per column scanned (the row-range check and the entry test `B i j = 1`) plus three per recorded
pivot (the row cursor increment and its `List` bookkeeping). This is a count attached to the data
actually produced by the scan, so it bounds the work done on this particular `B`. -/
def pivotReadCost {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) : ℕ :=
  2 * (increasingColumns n).length + 3 * (readPivotList B).length

/-- The read-off procedure is correct: for a matrix in reduced row echelon form, the list read
off directly from the columns is its pivot sequence. -/
theorem readPivotList_isPivotList {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) F} (hB : IsReducedRowEchelon B) :
    IsPivotList B (readPivotList B) := sorry

/-- The read-off procedure returns at most one pivot per row of the matrix. -/
theorem readPivotList_length_le_rows {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) : (readPivotList B).length ≤ m := sorry

/-- The read-off procedure returns at most one pivot per column of the matrix. -/
theorem readPivotList_length_le_cols {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) : (readPivotList B).length ≤ n := sorry

/-- The read-off list is the decisive representative of the pivot sequence: any pivot sequence of
`B` coincides with `readPivotList B`. -/
theorem readPivotList_eq_of_isPivotList {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) F} {l : List ℕ} (h : IsPivotList B l) :
    readPivotList B = l := sorry

/-- Exact operation count of the pivot read-off on `B`: two operations per column plus three per
recorded pivot. -/
theorem pivotReadCost_eq {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) :
    pivotReadCost B = 2 * n + 3 * (readPivotList B).length := sorry

/-- The pivot read-off on an `m × n` matrix performs at most `5 * n` operations in `F`, i.e. its
cost is bounded by a constant multiple of the number of columns. -/
theorem pivotReadCost_le {F : Type u} [Field F] [DecidableEq F] {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) F) : pivotReadCost B ≤ 5 * n := sorry

end Ch14

end
