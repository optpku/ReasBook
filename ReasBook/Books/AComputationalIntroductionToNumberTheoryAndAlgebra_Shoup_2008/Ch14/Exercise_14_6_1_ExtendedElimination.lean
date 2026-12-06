/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix

/-!
# Extended Gaussian elimination: shared row operations on `B` and on `X`

Plain Gaussian elimination produces `B = X * A` for a product `X = X_t * ⋯ * X_1` of elementary
matrices but never records `X`. Extended Gaussian elimination keeps `X` alongside `B`: `X` is
initialized to the identity matrix, and every elementary row operation performed on `B` is
performed simultaneously on `X`.

This module owns the concrete non-Prop data of the algorithm (the operation list and the two
matrix recursions) together with the two source consequences: the final matrices satisfy
`X * A = B` with `X` initialized to `1`, and the final `X` is invertible.
-/

public section

namespace Matrix.ExtendedGaussianElimination

universe u v
variable {I : Type u} {J : Type v} {R : Type v} [CommRing R] [Fintype I] [Fintype J]
  [DecidableEq I]


/-- One step of the `B`-recursion of extended Gaussian elimination: apply the elementary row
operation `op` to the matrix `C`. -/
def applyOpB (op : ElementaryRowOp I R) (C : Matrix I J R) : Matrix I J R :=
  op.act C

/-- One step of the `X`-recursion of extended Gaussian elimination: multiply the accumulating row
operation matrix `C` on the left by the matrix `op.toMatrix` of the same operation. -/
def applyOpX (op : ElementaryRowOp I R) (C : Matrix I I R) : Matrix I I R :=
  op.toMatrix * C

/-- The final `B` of a run of extended Gaussian elimination on `A` along the operation list
`ops`: the left fold of `act` over `ops`, starting from `A`. -/
def iterB (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) : Matrix I J R :=
  ops.foldl (fun C op => applyOpB op C) A

/-- The final `X` of a run of extended Gaussian elimination along the operation list `ops`: the
left fold of left multiplication by the corresponding elementary matrices, starting from `C`. -/
def iterX (ops : List (ElementaryRowOp I R)) (C : Matrix I I R) : Matrix I I R :=
  ops.foldl (fun C op => applyOpX op C) C

/-- The initial `B` of extended Gaussian elimination: the input matrix `A` itself. -/
abbrev initialB (A : Matrix I J R) : Matrix I J R :=
  A

/-- The initial `B` of extended Gaussian elimination is the input matrix `A` itself. -/
theorem initialB_eq (A : Matrix I J R) : initialB A = A := rfl

/-- The initial `X` of extended Gaussian elimination: the `m × m` identity matrix. -/
abbrev initialX : Matrix I I R :=
  1

/-- The initial `X` of extended Gaussian elimination is the `m × m` identity matrix. -/
theorem initialX_eq : (initialX : Matrix I I R) = 1 := rfl

/-- The `B`-matrix after the first `k` entries of the operation list `ops`. -/
def BAt (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) (k : ℕ) : Matrix I J R :=
  iterB A (ops.take k)

/-- The `X`-matrix after the first `k` entries of the operation list `ops`. -/
def XAt (ops : List (ElementaryRowOp I R)) (k : ℕ) : Matrix I I R :=
  iterX (ops.take k) 1

/-- A completed run of extended Gaussian elimination: the input `A`, the operation list
`ops` (the pivot choices of the algorithm), the final matrices `B` and `X`, and the defining
equations relating them to the recursion of `B` from `A` and of `X` from the identity. -/
structure Run (I : Type u) (J : Type v) (R : Type v)
    [CommRing R] [Fintype I] [Fintype J] [DecidableEq I] where
  /-- The input `m × n` matrix `A`. -/
  A : Matrix I J R
  /-- The elementary row operations performed, in order. -/
  ops : List (ElementaryRowOp I R)
  /-- The final `m × n` matrix `B`. -/
  B : Matrix I J R
  /-- The final `m × m` row operation matrix `X`. -/
  X : Matrix I I R
  /-- `B` is computed from `A` by the operations `ops`. -/
  finalB_eq : B = iterB A ops
  /-- `X` is computed from the identity by the same operations `ops`. -/
  finalX_eq : X = iterX ops 1

/-- The `X`-matrix after the first `k` entries of `ops` is the product of the elementary matrices
`op.toMatrix` of those `k` operations, in the source order `X_k ⋯ X_1`. -/
theorem XAt_eq_prod_take (ops : List (ElementaryRowOp I R)) (k : ℕ) :
    XAt ops k = (ops.take k |>.reverse |>.map ElementaryRowOp.toMatrix).prod := sorry

/-- The `X`-recursion step is literally the matrix action of the same row operation: left
multiplication by `op.toMatrix` coincides with applying `op` to the rows. -/
theorem applyOpX_eq_act (op : ElementaryRowOp I R) (C : Matrix I I R) :
    applyOpX op C = op.act C := sorry

/-- Source row update of `X` on a swap: `X` receives the same row swap as `B`. -/
theorem applyOpX_swapRows (i j : I) (C : Matrix I I R) :
    applyOpX (ElementaryRowOp.swapRows i j) C = ElementaryRowOp.swapRowRows i j C := sorry

/-- Source row update of `X` on a scaling by a nonzero scalar: the row `i` of `X` is multiplied
by the same factor used on `B`. -/
theorem applyOpX_scaleRow (i : I) (a : R) (ha : a ≠ 0) (C : Matrix I I R) :
    applyOpX (ElementaryRowOp.scaleRow i a ha) C = ElementaryRowOp.mulRow i a C := sorry

/-- Source row update of `X` on a row addition: row `i` of `X` becomes `Row_i(X) + c · Row_j(X)`,
the same rows updated on `B`. -/
theorem applyOpX_addRow (i j : I) (hij : i ≠ j) (c : R) (C : Matrix I I R) :
    applyOpX (ElementaryRowOp.addRow i j hij c) C = ElementaryRowOp.rowAdd i j c C := sorry

/-- The final `X` built from the identity by `ops` is the matrix product of the performed
elementary matrices in reverse operation order. -/
theorem iterX_eq_prod (ops : List (ElementaryRowOp I R)) :
    iterX ops 1 = (ops.reverse.map ElementaryRowOp.toMatrix).prod := sorry

/-- The final `X` built from the identity by `ops` is the matrix product of the performed
elementary matrices in reverse operation order, i.e. the source's `X = X_t X_{t-1} ⋯ X_1`. -/
theorem iterX_eq_prod_reverse (ops : List (ElementaryRowOp I R)) :
    iterX ops 1 = ((ops.map ElementaryRowOp.toMatrix).reverse).prod := sorry

/-- Extended Gaussian elimination on `A` along the operation list `ops`, with `B` and `X`
initialized to `A` and the identity matrix and updated in lockstep. -/
def fromInitial (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) :
    Run I J R where
  A := A
  ops := ops
  B := iterB A ops
  X := iterX ops 1
  finalB_eq := rfl
  finalX_eq := rfl

/-- The final `X` of the run `fromInitial A ops` is the matrix product of the performed
elementary matrices. -/
theorem fromInitial_X_eq_prod (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) :
    (fromInitial A ops).X = (ops.reverse.map ElementaryRowOp.toMatrix).prod := sorry

/-- The final `X` of the run `fromInitial A ops` is the matrix product of the performed elementary
matrices in reverse operation order, the source's `X = X_t X_{t-1} ⋯ X_1`. -/
theorem fromInitial_X_eq_prod_reverse (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) :
    (fromInitial A ops).X = ((ops.map ElementaryRowOp.toMatrix).reverse).prod := sorry

/-- The final `B` of a run built by `fromInitial` is the fold `iterB` of the operations over the
input `A`. -/
theorem fromInitial_B_eq (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) :
    (fromInitial A ops).B = iterB A ops := sorry

/-- The final `X` of a run built by `fromInitial` is `iterX ops 1`: the identity matrix
updated by all of `ops` in order. -/
theorem fromInitial_X_eq (A : Matrix I J R) (ops : List (ElementaryRowOp I R)) :
    (fromInitial A ops).X = iterX ops 1 := sorry

/-- Extended Gaussian elimination is correct: the final matrices satisfy `X * A = B`, since `X`
starts at the identity and receives exactly the elementary row operations applied to `B`. -/
theorem x_mul_A_eq_B (E : Run I J R) : E.X * E.A = E.B := sorry

/-- The final matrix `X` of extended Gaussian elimination is invertible, being a product of the
elementary matrices of the performed operations. -/
theorem isUnit_X (E : Run I J R) (hops : ∀ op ∈ E.ops, IsUnit op.toMatrix) : IsUnit E.X := sorry

/-- Invertibility of the final `X` in determinant form: `X.det` is a unit of `R`. -/
theorem isUnit_X_det (E : Run I J R) (hops : ∀ op ∈ E.ops, IsUnit op.toMatrix) : IsUnit E.X.det := sorry


end Matrix.ExtendedGaussianElimination

end
