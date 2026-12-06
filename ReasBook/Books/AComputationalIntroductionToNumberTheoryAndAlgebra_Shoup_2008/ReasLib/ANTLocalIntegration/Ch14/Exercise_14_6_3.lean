/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_6_3_PivotRead

/-!
# Exercise 14.6.3: reading the pivot sequence in linear time

For a matrix `B : Matrix (Fin m) (Fin n) F` over a field `F` in reduced row echelon form, the
pivot sequence is read directly off the columns: scan the columns left to right, recording each
column whose entry in the current cursor row is `1` and advancing the cursor. The read-off is the
concrete non-Prop datum `Ch14.readPivotList B`, it agrees with the canonical owner
`Ch14.IsPivotList`, and it performs at most one field-entry test per column, so its cost
`Ch14.pivotReadCost B` is at most `n` tests, i.e. `O(n)` as the number of columns grows.

The pivot-sequence notion, its uniqueness, and the reduced row echelon form owner live in
`Ch14.Remark_14_6_1_PivotList`, `Ch14.Remark_14_6_1_Uniqueness` and
`Ch14.Exercise_14_8_3_RREF`; the read-off procedure itself lives in
`Ch14.Exercise_14_6_3_PivotRead`.

The uploaded source bundle states this exercise as Exercise 14.12 (§14.4 numbering differs from
the item label); the label `Exercise 14.6.3` of this item is preserved verbatim.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F] [DecidableEq F]
variable {m n : ℕ}

/-- Exercise 14.6.3 (1): for a matrix `B` in reduced row echelon form, the read-off scan
`Ch14.readPivotList` is a genuine pivot sequence of `B`, of length at most `n`. -/
theorem exercise_14_6_3_1 {B : Matrix (Fin m) (Fin n) F} (hB : IsReducedRowEchelon B) :
    IsPivotList B (readPivotList B) ∧ (readPivotList B).length ≤ n := sorry

/-- Exercise 14.6.3 (2): computing the pivot sequence of an `m × n` matrix `B` by the read-off
scan `Ch14.readPivotList` uses `O(n)` operations in `F`: at most one entry test per column, and at
most twice that many operations once cursor increments and list bookkeeping are counted, so
`Ch14.pivotReadCost B ≤ 5 * n`. -/
theorem exercise_14_6_3_2 {B : Matrix (Fin m) (Fin n) F} (hB : IsReducedRowEchelon B) :
    pivotReadCost B ≤ 5 * n := sorry

end Ch14

end
