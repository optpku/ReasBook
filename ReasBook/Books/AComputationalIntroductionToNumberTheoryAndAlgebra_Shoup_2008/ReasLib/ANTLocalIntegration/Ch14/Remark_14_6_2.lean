/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3_ElementaryRowOp
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_4_Elimination

open Matrix

/-!
# Remark 14.6.2

Basic Gaussian elimination transforms `A ∈ F^{m×n}` into a matrix `B ∈ F^{m×n}` in reduced row
echelon form by a sequence of elementary row operations. The three operation types are owned by
`Matrix.ElementaryRowOp`:

* Type I: swap two rows, `Matrix.ElementaryRowOp.swapRows`;
* Type II: multiply a row by a non-zero scalar, `Matrix.ElementaryRowOp.scaleRow`;
* Type III: add a scalar multiple of one row to a different row, `Matrix.ElementaryRowOp.addRow`.

The output and the operation sequence are the concrete loop data `rrefB A` and `rrefOps A` of
Fig. 14.1; the companion theorems below relate that concrete output to the RREF predicate and
to the recorded operation sequence.
-/

public section

namespace Matrix.GaussianElimination

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Remark 14.6.2 (1): Gaussian elimination transforms `A ∈ F^{m×n}` into the matrix
`rrefB A ∈ F^{m×n}`, which is in reduced row echelon form. -/
theorem gaussianElimination_isReducedRowEchelon (A : Matrix (Fin m) (Fin n) F) :
    Ch14.IsReducedRowEchelon (rrefB A) := sorry

/-- Remark 14.6.2 (2): the output `rrefB A` is obtained from `A` by the recorded sequence
`rrefOps A` of elementary row operations, each of one of the three types
`ElementaryRowOp.swapRows` (Type I), `ElementaryRowOp.scaleRow` (Type II) and
`ElementaryRowOp.addRow` (Type III). -/
theorem gaussianElimination_ops (A : Matrix (Fin m) (Fin n) F) :
    rrefB A = (rrefOps A).foldl (fun C op ↦ op.act C) A := sorry

end Matrix.GaussianElimination

end
