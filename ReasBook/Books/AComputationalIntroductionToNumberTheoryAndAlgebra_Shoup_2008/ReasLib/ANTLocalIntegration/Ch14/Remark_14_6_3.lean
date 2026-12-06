/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3_ElementaryRowOp

open Matrix

public section

universe u v

/-- Remark 14.6.3: Applying any specific elementary row operation to an `m × n` matrix `C`
(here `C : Matrix I J R`) can be effected by multiplying `C` on the left by a suitable
`m × m` matrix `X`. The matrix `X` of a particular elementary row operation is obtained by
applying the same operation to the identity matrix, and it is invertible. The three operation
types are row swap, multiplication of a row by a nonzero scalar, and addition of a scalar
multiple of one row to a different row.

(1) The operation `op.act` on `C` equals the left product `op.toMatrix * C`. -/
theorem Matrix.ElementaryRowOp.act_eq_mul_of_rows {I J : Type u} {R : Type v} [CommRing R]
    [Fintype I] [Fintype J] [DecidableEq I] (op : ElementaryRowOp I R) (C : Matrix I J R) :
    op.act C = op.toMatrix * C := sorry

/-- Remark 14.6.3 (2): the matrix `op.toMatrix` corresponding to an elementary row operation,
obtained from the identity matrix, is invertible. -/
theorem Matrix.ElementaryRowOp.toMatrix_isUnit_of_rows {I : Type u} {R : Type v} [Field R]
    [Fintype I] [DecidableEq I] (op : ElementaryRowOp I R) : IsUnit op.toMatrix := sorry

/-- Remark 14.6.3: the matrix of an elementary row operation is obtained by applying the same
operation to the identity matrix. -/
theorem Matrix.ElementaryRowOp.toMatrix_eq_act_on_identity {I : Type u} {R : Type v} [CommRing R]
    [Fintype I] [DecidableEq I] (op : ElementaryRowOp I R) :
    op.toMatrix = op.act (1 : Matrix I I R) := sorry

end
