/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Basis.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_ColumnNullSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace

/-!
# The column null space: free-column coordinates and a concrete basis

Source Exercise 14.15. In the Gaussian elimination setup `X * A = B`, with `X` an invertible
`m × m` matrix and `B` an `m × n` matrix in reduced row echelon form with pivot count `r`, the
column null space `{z ∈ F^{n×1} : Az = 0}` of `A` (owned by `Ch14.columnNullSpace` as
`LinearMap.ker A.mulVecLin`) has dimension `n - r` and admits a basis obtained from the free
(non-pivot) columns of `B`: for a free column index `j`, the vector whose `j`-th entry is `1`, whose
entries at the other free columns are `0`, and whose entries at the `i`-th pivot column are
`-B(i,j)`, is annihilated by `A`.

This module owns that computational output as data:

* `Ch14.nonPivotColumn` and `Ch14.freeColumn`: the increasing enumeration of the free columns;
* `Ch14.freeNullVector`: a concrete vector of `F^n` for each free column, with the entries above;
* `Ch14.columnNullSpaceBasis`: the basis of `Ch14.columnNullSpace B` indexed by `Fin (n - r)`,
  given by the free columns of `B`;
* `Ch14.columnNullSpaceBasis_emerge_coord`, `Ch14.columnNullSpaceBasis_rect_coord`: the
  specification of its coordinates, matching `freeNullVector`;
* `Ch14.finrank_columnNullSpace`: `dim_F columnNullSpace B = n - r`.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-! ### Pivot and free column indices -/

/-- The set of pivot columns `{p i : i : Fin r}` of a pivoting matrix with pivot map
`p : Fin r → Fin n`. -/
def pivotColumn {n : ℕ} {r : ℕ} (p : Fin r → Fin n) : Finset (Fin n) :=
  Finset.univ.image p

/-- The complement `Fin n \ {p i : i : Fin r}` of the pivot columns: the *free* (non-pivot)
columns of a matrix with pivot map `p`. -/
def nonPivotColumn {n : ℕ} {r : ℕ} (p : Fin r → Fin n) : Finset (Fin n) :=
  Finset.univ \ pivotColumn p

/-- The number of free columns of a pivoting matrix with pivot map `p : Fin r → Fin n`, namely
`n - r`. -/
theorem card_nonPivotColumn {n : ℕ} {r : ℕ} (hrn : r ≤ n) {p : Fin r → Fin n}
    (hp : StrictMono p) : (nonPivotColumn p).card = n - r := sorry

/-- The increasing enumeration of the free columns of a matrix with pivot map `p : Fin r → Fin n`:
the `i`-th free column of `B`. -/
def freeColumn {n : ℕ} {r : ℕ} (hrn : r ≤ n) {p : Fin r → Fin n} (hp : StrictMono p) :
    Fin (n - r) → Fin n :=
  (nonPivotColumn p).orderEmbOfFin (card_nonPivotColumn hrn hp)

/-- Specification of `freeColumn`: it is the increasing enumeration of the complement of the pivot
columns, i.e. the `i`-th free column is a free column and the enumeration is strictly increasing. -/
theorem freeColumn_strictMono_mem {n : ℕ} {r : ℕ} (hrn : r ≤ n) {p : Fin r → Fin n}
    (hp : StrictMono p) :
    StrictMono (freeColumn hrn hp) ∧ ∀ i : Fin (n - r), freeColumn hrn hp i ∈ nonPivotColumn p :=
  sorry

/-! The pivot data of `B` is consumed through the atomic clauses `hleft`, `habove`, `hpiv`,
`hzero` of `Ch14.IsReducedRowEchelon`; the free-column vectors form the
`Ch14.columnNullSpaceBasis` data. -/

/-! ### The free-column vectors -/

/-- The free-column vector of the reduced row echelon matrix `B` at the free column `j`: its
`j`-th entry is `1`, its entries at the other free columns are `0`, and its entry at the `i`-th
pivot column `p i` is `-B(i, j)`. Solving `B z = 0` with these free entries yields this vector. -/
noncomputable def freeNullVector {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ} (hrB : r ≤ m)
    {p : Fin r → Fin n} (_hp : StrictMono p) (j : Fin n) : Fin n → F := fun k ↦
  if hk : ∃ i : Fin r, p i = k then -B (Fin.castLE hrB (Classical.choose hk)) j else
    if k = j then 1 else 0

/-- The `j`-th free-column vector takes the value `1` in the free column `j`. -/
theorem freeNullVector_self {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ} (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p) {j : Fin n} (hj : j ∉ pivotColumn p) :
    freeNullVector B hrB hp j j = 1 := sorry

/-- At a pivot column `p i`, the free-column vector at the free column `j` takes the value
`-B(i, j)`, from which `B z = 0` is read off column by column. -/
theorem freeNullVector_pivot {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ} (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p) {j : Fin n} (hj : j ∉ pivotColumn p) (i : Fin r) :
    freeNullVector B hrB hp j (p i) = -B (Fin.castLE hrB i) j := sorry

/-- The free-column vectors at the distinct free columns form a linearly independent family
indexed by `Fin (n - r)`. -/
theorem freeNullVector_linearIndependent {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p) (hrn : r ≤ n) :
    LinearIndependent F (fun i : Fin (n - r) ↦ freeNullVector B hrB hp (freeColumn hrn hp i)) :=
  sorry

/-- Dimension statement of the source: the column null space of `B` has dimension `n - r`, where
`r` is the pivot count. Each free-column vector of `B` lies in the column null space of `B`. -/
theorem freeNullVector_mem_columnNullSpace {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)
    (hrn : r ≤ n) (j : Fin n) (hj : j ∉ pivotColumn p) :
    freeNullVector B hrB hp j ∈ columnNullSpace B := sorry

/-! ### The basis of the column null space -/

/-- The free columns of the reduced row echelon matrix `B` span the column null space of the
matrix whose reduced row echelon form is `B`: the columns of `B` at pivot positions form the
identity pattern, so every vector of `columnNullSpace B` is determined by its free entries, and
these are exactly the free-column vectors `freeNullVector`. -/
theorem span_freeNullVector_eq {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ} (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)
    (hrn : r ≤ n) :
    Submodule.span F (Set.range fun i : Fin (n - r) ↦
      freeNullVector B hrB hp (freeColumn hrn hp i)) = columnNullSpace B := sorry

/-- The concrete basis of the column null space of `B` given by the free columns of the reduced
row echelon matrix `B`: its `i`-th vector has `1` at the free column `freeColumn i`, `0` at the
other free columns, and `-B(i', freeColumn i)` at the `i'`-th pivot column. -/
noncomputable def columnNullSpaceBasis {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n) :
    Module.Basis (Fin (n - r)) F (columnNullSpace B) :=
  (Module.Basis.span (freeNullVector_linearIndependent B hrB hp hrn)).map
    (LinearEquiv.ofEq _ _ (span_freeNullVector_eq B hrB hp hleft habove hpiv hzero hrn))

/-- Specification of the basis `columnNullSpaceBasis`: its `i`-th vector is the free-column vector
`freeNullVector` at the free column `freeColumn i` of `B`. -/
theorem columnNullSpaceBasis_apply {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m) {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0) (hrn : r ≤ n)
    (i : Fin (n - r)) :
    ((columnNullSpaceBasis B hrB hp hleft habove hpiv hzero hrn i :
        columnNullSpace B) : Fin n → F) =
      freeNullVector B hrB hp (freeColumn hrn hp i) := sorry

/-- Coordinates of an element of the column null space of `B` in the basis
`columnNullSpaceBasis`, tested against the `j`-th pivot column of `B`: the `i`-th coordinate is
`-B(i, j)` for every free column `j` in the support. -/
theorem columnNullSpaceBasis_coord_pivot {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)
    (hrn : r ≤ n) (z : columnNullSpace B) (i : Fin r) :
    ((z : Fin n → F)) (p i) =
      ∑ q : Fin (n - r),
        (columnNullSpaceBasis B hrB hp hleft habove hpiv hzero hrn).repr z q *
          (-B (Fin.castLE hrB i) (freeColumn hrn hp q)) := sorry

/-- Coordinates of an element `z` of the column null space of `B` in the basis
`columnNullSpaceBasis`, tested against the `j`-th free column of `B`: the `i`-th coordinate is the
entry `z_j` of `z` at the free column `j`, so the free entries of `z` are recovered by adding
`B z = 0` to the free variables. -/
theorem columnNullSpaceBasis_coord_free {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)
    (hrn : r ≤ n) (z : columnNullSpace B) (q : Fin (n - r)) :
    (columnNullSpaceBasis B hrB hp hleft habove hpiv hzero hrn).repr z q =
      (z : Fin n → F) (freeColumn hrn hp q) := sorry

/-- Membership: each basis vector of `columnNullSpaceBasis` lies in the column null space of `A`,
i.e. satisfies `A *ᵥ z = 0`. -/
theorem columnNullSpaceBasis_mem {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)
    (hrn : r ≤ n) (i : Fin (n - r)) :
    B *ᵥ ((columnNullSpaceBasis B hrB hp hleft habove hpiv hzero hrn i :
      columnNullSpace B) : Fin n → F) = 0 := sorry

/-- Dimension formula of the source: the column null space of `B` has dimension `n - r`, where `r`
is the pivot count of the reduced row echelon form `B`. -/
theorem finrank_columnNullSpace_of_pivot_data {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) {r : ℕ}
    (hrB : r ≤ m)
    {p : Fin r → Fin n} (hp : StrictMono p)
    (hleft : ∀ i : Fin r, ∀ j : Fin n, (j : ℕ) < (p i : ℕ) → B (Fin.castLE hrB i) j = 0)
    (habove : ∀ i' i : Fin r, (i' : ℕ) < (i : ℕ) → B (Fin.castLE hrB i') (p i) = 0)
    (hpiv : ∀ i : Fin r, B (Fin.castLE hrB i) (p i) = 1)
    (hzero : ∀ i : Fin m, r ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0)
    (hrn : r ≤ n) :
    Module.finrank F (columnNullSpace B) = n - r := sorry

end Ch14

end
