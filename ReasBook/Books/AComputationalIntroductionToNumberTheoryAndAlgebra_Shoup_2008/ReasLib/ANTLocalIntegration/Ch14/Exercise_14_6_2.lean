/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3_ElementaryRowOp

open Matrix

public section

universe u v

/-- Exercise 14.6.2: for each type of elementary row operation, the corresponding matrix `X`
together with its inverse `X⁻¹`. The owners are `Matrix.ElementaryRowOp.toMatrix` for `X` and
`Matrix.ElementaryRowOp.concreteInv` for `X⁻¹`; the three clauses below give the matrices and
inverses of the three operation types explicitly.

(1) A row swap corresponds to the swap matrix `Matrix.swap R i j`, which is its own inverse. -/
theorem Matrix.ElementaryRowOp.exercise_inv_swapRows {I : Type u} {R : Type v} [CommRing R]
    [Fintype I] [DecidableEq I] (i j : I) :
    (Matrix.swap R i j)⁻¹ = Matrix.swap R i j :=
  toMatrix_swapRows_inv i j

/-- Exercise 14.6.2 (2): multiplying a row by a nonzero scalar `a` corresponds to the scalar
matrix `Matrix.scalar I a`, whose inverse is the scalar matrix on the inverse scalar. -/
theorem Matrix.ElementaryRowOp.exercise_inv_scaleRow {I : Type u} {R : Type v} [Field R]
    [Fintype I] [DecidableEq I] (i : I) (a : R) (ha : a ≠ 0) :
    (mulRow i a (1 : Matrix I I R))⁻¹ = mulRow i (scaleInv a) (1 : Matrix I I R) :=
  toMatrix_scaleRow_inv i a ha

/-- Exercise 14.6.2 (3): adding `c` times row `j` to row `i` (`i ≠ j`) corresponds to the
transvection `Matrix.transvection i j c`, whose inverse is the transvection with scalar `-c`. -/
theorem Matrix.ElementaryRowOp.exercise_inv_addRow {I : Type u} {R : Type v} [CommRing R]
    [Fintype I] [DecidableEq I] (i j : I) (hij : i ≠ j) (c : R) :
    (Matrix.transvection i j c)⁻¹ = Matrix.transvection i j (-c) :=
  toMatrix_addRow_inv i j hij c

/-- Exercise 14.6.2, combined form: the matrix `op.toMatrix` corresponding to any elementary
row operation, and its inverse `op.concreteInv`, satisfy `op.toMatrix * op.concreteInv = 1`. -/
theorem Matrix.ElementaryRowOp.mul_concreteInv_eq_one {I : Type u} {R : Type v}
    [Field R] [Fintype I] [DecidableEq I] (op : ElementaryRowOp I R) :
    op.toMatrix * op.concreteInv = 1 :=
  toMatrix_mul_concreteInv op

end
