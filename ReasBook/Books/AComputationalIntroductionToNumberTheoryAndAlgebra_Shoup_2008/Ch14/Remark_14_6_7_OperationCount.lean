/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_4_Elimination

/-!
# Operation counts for basic Gaussian elimination (Remark 14.6.7)

Counting facts behind the cost of the run of Fig. 14.1 (`Matrix.GaussianElimination.rrefOps`),
stated as upper bounds on the two quantities used by the cost estimate:

* the elimination block of one pivot step (`eliminateOps`) has at most `m + 1` operations
  (`eliminateOps_length_le`);
* each of the `n` columns either leaves the history unchanged or appends one elimination block of
  at most `m + 2` operations (`stepColumn_length_le`);
* replayed over `n` columns, the history therefore has at most `n * (m + 2)` operations
  (`rrefOps_length_le`), which is linear in `m n` up to a constant.

These are deliberately only upper bounds: no exact count of the history is claimed.
-/

public section

namespace Matrix.GaussianElimination

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- The elimination block of one pivot step has at most one row swap, one row scaling, and one row
addition per row, hence at most `m + 1` operations on an `m × n` matrix. -/
theorem eliminateOps_length_le (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r < m) (j : Fin n)
    (ℓ : Fin m) (h : B ℓ j ≠ 0) : (eliminateOps B r hr j ℓ h).length ≤ m + 1 := sorry

/-- One column of the run of Fig. 14.1 either leaves the history of performed elementary row
operations unchanged or appends one elimination block of at most `m + 1` operations, hence at most
`m + 2` operations in total. -/
theorem stepColumn_length_le (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m) (j : Fin n)
    (ops : List (ElementaryRowOp (Fin m) F)) :
    (stepColumn B r hr j ops).2.2.length ≤ ops.length + (m + 2) := sorry

/-- The run of Fig. 14.1 on an `m × n` matrix records at most `m + 2` operations per column, so the
whole history `rrefOps A` has at most `n * (m + 2)` elementary row operations. -/
theorem rrefOps_length_le (A : Matrix (Fin m) (Fin n) F) :
    (rrefOps A).length ≤ n * (m + 2) := sorry

end Matrix.GaussianElimination

end
