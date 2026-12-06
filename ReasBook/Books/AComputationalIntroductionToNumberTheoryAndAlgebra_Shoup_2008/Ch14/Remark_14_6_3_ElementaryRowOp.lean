/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.Swap
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix

public section

/-- An elementary row operation on the rows indexed by `I`, over a commutative ring `R`: swap two
rows, multiply one row by a nonzero scalar, or add a scalar multiple of one row to a different
row. The scale constructor carries the scalar together with a proof that it is nonzero, and the
add constructor carries the hypothesis `i ≠ j` expressing that the target and source rows differ. -/
inductive Matrix.ElementaryRowOp (I R : Type*) [CommRing R] where
  /-- Swap the rows indexed by `i` and `j`. -/
  | swapRows (i j : I) : ElementaryRowOp I R
  /-- Multiply the row indexed by `i` by the nonzero scalar `a`. -/
  | scaleRow (i : I) (a : R) (ha : a ≠ 0) : ElementaryRowOp I R
  /-- Add `c` times the row indexed by `j` to the row indexed by `i`, with `i ≠ j`. -/
  | addRow (i j : I) (hij : i ≠ j) (c : R) : ElementaryRowOp I R

namespace Matrix.ElementaryRowOp

/-- The operation of swapping the rows indexed by `i` and `j` on a matrix `C`; rows `i` and `j`
are exchanged and all other rows are unchanged. -/
def swapRowRows {I J R : Type*} [CommRing R] [DecidableEq I] (i j : I) (C : Matrix I J R) :
    Matrix I J R :=
  Matrix.of fun k b => if k = i then C j b else if k = j then C i b else C k b

/-- The operation of multiplying the row indexed by `i` by the scalar `a` on a matrix `C`. -/
def mulRow {I J R : Type*} [CommRing R] [DecidableEq I] (i : I) (a : R) (C : Matrix I J R) :
    Matrix I J R :=
  C.updateRow i fun b => a * C i b

/-- The operation of adding `c` times the row indexed by `j` to the row indexed by `i` on a matrix
`C`. -/
def rowAdd {I J R : Type*} [CommRing R] [DecidableEq I] (i j : I) (c : R) (C : Matrix I J R) :
    Matrix I J R :=
  C.updateRow i fun b => C i b + c * C j b

/-- The concrete application of the elementary row operation `op` to a matrix `C`. -/
def act {I J R : Type*} [CommRing R] [DecidableEq I] :
    ElementaryRowOp I R → Matrix I J R → Matrix I J R
  | swapRows i j, C => swapRowRows i j C
  | scaleRow i a _, C => mulRow i a C
  | addRow i j _ c, C => rowAdd i j c C

/-- If `a * a' = 1`, then `a'` is nonzero. -/
theorem eq_zero_of_mul_eq_one {R : Type*} [CommRing R] {a a' : R} (ha : a ≠ 0) (h : a * a' = 1) :
    a' = 0 → False := sorry

/-- The inverse of the elementary row operation `op`, given by reversing the swap, scaling by the
inverse scalar, or adding the negative scalar multiple; this is the explicit non-Prop witness
that the elementary matrix is a unit. The inverse operation is supplied explicitly, since a
commutative ring carries no general `Inv` instance, together with the law `hmul` that it inverts
nonzero scalars. -/
def inv {I R : Type*} [CommRing R] (ha' : R → R)
    (hmul : ∀ (a : R) (_ : a ≠ 0), a * ha' a = 1) : ElementaryRowOp I R → ElementaryRowOp I R
  | swapRows i j => swapRows j i
  | scaleRow i a ha => scaleRow i (ha' a) (eq_zero_of_mul_eq_one ha (hmul a ha))
  | addRow i j hij c => addRow i j hij (-c)

/-- The matrix of the elementary row operation `op`, obtained by applying `op` to the identity
matrix: `Matrix.swap` for a row swap, a diagonal matrix with a single altered entry for a row scaling, and
`Matrix.transvection` for adding a scalar multiple of one row to another. -/
def toMatrix {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I] :
    ElementaryRowOp I R → Matrix I I R
  | swapRows i j => Matrix.swap R i j
  | scaleRow i a _ => mulRow i a (1 : Matrix I I R)
  | addRow i j _ c => Matrix.transvection i j c

/-- The inverse of the scalar `a` used by the inverse matrix of a row scaling: a chosen scalar
`b` with `a * b = 1` if one exists, and `0` otherwise. The law `a * scaleInv a = 1` for nonzero
`a` is `scaleInv_mul`. -/
noncomputable def scaleInv {R : Type*} [CommRing R] (a : R) : R :=
  open Classical in
  if h : ∀ b : R, a * b ≠ 1 then 0 else Classical.choose (Classical.not_forall.mp h)

/-- For a nonzero scalar `a`, the chosen scalar inverse `scaleInv a` inverts `a` on the left. -/
theorem scaleInv_mul {R : Type*} [Field R] {a : R} (ha : a ≠ 0) : a * scaleInv a = 1 := sorry

/-- For a nonzero scalar `a`, the chosen scalar inverse `scaleInv a` inverts `a` on the right. -/
theorem mul_scaleInv {R : Type*} [Field R] {a : R} (ha : a ≠ 0) : scaleInv a * a = 1 := sorry

/-- The matrix corresponding to the inverse of the elementary row operation `op`: the swap
matrix for a row swap, the diagonal matrix with the scaled entry `scaleInv a` for a row scaling, and the transvection
with scalar `-c` for a row addition. -/
noncomputable def concreteInv {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I] :
    ElementaryRowOp I R → Matrix I I R
  | swapRows i j => Matrix.swap R i j
  | scaleRow i a _ => mulRow i (scaleInv a) (1 : Matrix I I R)
  | addRow i j _ c => Matrix.transvection i j (-c)

/-- The swap matrix is its own inverse, as a product on the left. -/
theorem swap_mul_self_eq_one {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i j : I) : Matrix.swap R i j * Matrix.swap R i j = (1 : Matrix I I R) := sorry

/-- A nonzero scalar matrix is inverted on the left by the diagonal matrix with the scaled entry `scaleInv a`. -/
theorem scale_mul_eq_one {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (i : I) (a : R) (ha : a ≠ 0) :
    mulRow i a (1 : Matrix I I R) * mulRow i (scaleInv a) (1 : Matrix I I R) = (1 : Matrix I I R) := sorry

/-- A nonzero scalar matrix is inverted on the right by the diagonal matrix with the scaled entry `scaleInv a`. -/
theorem mul_scale_eq_one {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (i : I) (a : R) (ha : a ≠ 0) :
    mulRow i (scaleInv a) (1 : Matrix I I R) * mulRow i a (1 : Matrix I I R) = (1 : Matrix I I R) := sorry

/-- A transvection is inverted on the left by the transvection with opposite scalar. -/
theorem add_mul_eq_one {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) (c : R) :
    Matrix.transvection i j c * Matrix.transvection i j (-c) = (1 : Matrix I I R) := sorry

/-- A transvection is inverted on the right by the transvection with opposite scalar. -/
theorem mul_add_eq_one {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    {i j : I} (hij : i ≠ j) (c : R) :
    Matrix.transvection i j (-c) * Matrix.transvection i j c = (1 : Matrix I I R) := sorry

/-- `concreteInv` inverts `toMatrix` on the left. -/
theorem concreteInv_mul_toMatrix {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (op : ElementaryRowOp I R) : op.concreteInv * op.toMatrix = 1 := sorry

/-- `concreteInv` inverts `toMatrix` on the right. -/
theorem toMatrix_mul_concreteInv {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (op : ElementaryRowOp I R) : op.toMatrix * op.concreteInv = 1 := sorry

/-- The inverse matrix of a row swap is the swap matrix itself. -/
theorem toMatrix_swapRows_inv {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i j : I) : (Matrix.swap R i j)⁻¹ = Matrix.swap R i j := sorry

/-- The inverse matrix of a row scaling is the scalar matrix on the inverse scalar. -/
theorem toMatrix_scaleRow_inv {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (i : I) (a : R) (ha : a ≠ 0) :
    (mulRow i a (1 : Matrix I I R))⁻¹ = mulRow i (scaleInv a) (1 : Matrix I I R) := sorry

/-- The inverse matrix of a row addition is the transvection with the opposite scalar. -/
theorem toMatrix_addRow_inv {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i j : I) (hij : i ≠ j) (c : R) :
    (Matrix.transvection i j c)⁻¹ = Matrix.transvection i j (-c) := sorry

/-- The inverse of the elementary matrix `op.toMatrix` is the concrete inverse matrix
`op.concreteInv`. -/
theorem toMatrix_inv {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (op : ElementaryRowOp I R) : op.toMatrix⁻¹ = op.concreteInv := sorry

/-- The matrix of a row swap, followed by its inverse, is the identity. -/
theorem swapRows_toMatrix_mul_inv {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i j : I) :
    (swapRows (R := R) i j).toMatrix * (swapRows (R := R) i j).concreteInv = 1 := sorry

/-- The matrix of a row scaling, followed by its inverse, is the identity. -/
theorem scaleRow_toMatrix_mul_inv {I R : Type*} [Field R] [Fintype I] [DecidableEq I]
    (i : I) (a : R) (ha : a ≠ 0) :
    (scaleRow (R := R) i a ha).toMatrix * (scaleRow (R := R) i a ha).concreteInv = 1 := sorry

/-- The matrix of a row addition, followed by its inverse, is the identity. -/
theorem addRow_toMatrix_mul_inv {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i j : I) (hij : i ≠ j) (c : R) :
    (addRow (R := R) i j hij c).toMatrix * (addRow (R := R) i j hij c).concreteInv = 1 := sorry

/-- The inverse operation acts on rectangular matrices by left multiplication with the
concrete inverse matrix. -/
theorem act_inv_eq_concreteInv_mul {I J R : Type*} [Field R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (op : ElementaryRowOp I R) (C : Matrix I J R) :
    (op.inv scaleInv (fun a ha => scaleInv_mul ha)).act C = op.concreteInv * C := sorry

/-- On a row swap, `act` is the concrete row-swapping operation. -/
theorem act_swapRows {I J R : Type*} [CommRing R] [DecidableEq I] (i j : I) (C : Matrix I J R) :
    act (swapRows i j) C = swapRowRows i j C := sorry

/-- On a row scaling, `act` is the concrete row-scaling operation. -/
theorem act_scaleRow {I J R : Type*} [CommRing R] [DecidableEq I] (i : I) (a : R) (ha : a ≠ 0)
    (C : Matrix I J R) :
    act (scaleRow i a ha) C = mulRow i a C := sorry

/-- On a row addition, `act` is the concrete row-addition operation. -/
theorem act_addRow {I J R : Type*} [CommRing R] [DecidableEq I] (i j : I) (hij : i ≠ j)
    (c : R) (C : Matrix I J R) : act (addRow i j hij c) C = rowAdd i j c C := sorry

/-- The matrix of a row swap is `Matrix.swap`. -/
theorem toMatrix_swapRows {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I] (i j : I) :
    toMatrix (swapRows (R := R) i j) = Matrix.swap R i j := sorry

/-- The matrix of a row scaling is the identity matrix with one diagonal entry replaced by the scalar. -/
theorem toMatrix_scaleRow {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i : I) (a : R) (ha : a ≠ 0) :
    toMatrix (scaleRow (R := R) i a ha) = mulRow i a (1 : Matrix I I R) := sorry

/-- The matrix of a row addition is the transvection `Matrix.transvection i j c`. -/
theorem toMatrix_addRow {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (i j : I) (hij : i ≠ j) (c : R) :
    toMatrix (addRow (R := R) i j hij c) = Matrix.transvection i j c := sorry

/-- A row swap is its own inverse as an operation. -/
theorem swapRows_inv_swapRows {I R : Type*} [CommRing R] (ha' : R → R)
    (hmul : ∀ (a : R) (_ : a ≠ 0), a * ha' a = 1) (i j : I) :
    inv ha' hmul (swapRows (R := R) i j) = swapRows (R := R) j i := sorry

/-- The inverse of a row scaling is scaling by the inverse scalar, which is nonzero because `a`
is. -/
theorem inv_scaleRow {I R : Type*} [CommRing R] (ha' : R → R)
    (hmul : ∀ (a : R) (_ : a ≠ 0), a * ha' a = 1) (i : I) (a : R) (ha : a ≠ 0) :
    inv ha' hmul (scaleRow (R := R) i a ha) =
      scaleRow (R := R) i (ha' a) (eq_zero_of_mul_eq_one ha (hmul a ha)) := sorry

/-- The inverse of a row addition is adding the negative scalar multiple. -/
theorem inv_addRow {I R : Type*} [CommRing R] (ha' : R → R)
    (hmul : ∀ (a : R) (_ : a ≠ 0), a * ha' a = 1) (i j : I) (hij : i ≠ j) (c : R) :
    inv ha' hmul (addRow (R := R) i j hij c) = addRow (R := R) i j hij (-c) := sorry

/-- The inverse operation undoes `op`: the product `op.inv.toMatrix * op.toMatrix` is the
identity matrix. -/
theorem inv_toMatrix_mul_toMatrix {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (ha' : R → R) (hmul : ∀ (a : R) (_ : a ≠ 0), a * ha' a = 1) (op : ElementaryRowOp I R) :
    (op.inv ha' hmul).toMatrix * op.toMatrix = 1 := sorry

/-- `toMatrix` reverses the order of `inv`: the matrix of the inverse operation is the
inverse of the matrix of `op` on the right as well. -/
theorem toMatrix_mul_inv_toMatrix {I R : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    (ha' : R → R) (hmul : ∀ (a : R) (_ : a ≠ 0), a * ha' a = 1) (op : ElementaryRowOp I R) :
    op.toMatrix * (op.inv ha' hmul).toMatrix = 1 := sorry

/-- The row-swap operation agrees with left multiplication by `Matrix.swap`. -/
theorem swapRowRows_eq_swap_mul {I J R : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (i j : I) (C : Matrix I J R) :
    swapRowRows i j C = Matrix.swap R i j * C := sorry

/-- The row-scaling operation agrees with left multiplication by the scalar matrix
`Matrix.scalar`. -/
theorem mulRow_eq_scalar_mul {I J R : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (i : I) (a : R) (C : Matrix I J R) :
    mulRow i a C = mulRow i a (1 : Matrix I I R) * C := sorry

/-- The row-addition operation agrees with left multiplication by the transvection
`Matrix.transvection i j c`. -/
theorem rowAdd_eq_transvection_mul {I J R : Type*} [CommRing R] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] (i j : I) (c : R) (C : Matrix I J R) :
    rowAdd i j c C = Matrix.transvection i j c * C := sorry

end Matrix.ElementaryRowOp

end
