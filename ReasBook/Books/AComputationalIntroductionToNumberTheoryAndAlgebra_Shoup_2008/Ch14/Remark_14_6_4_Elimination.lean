/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3_ElementaryRowOp
public import Mathlib.Data.Matrix.Mul

open Matrix

/-!
# Basic Gaussian elimination (Fig. 14.1)

This module owns the concrete, computable data of the basic Gaussian elimination algorithm of
Section 14.4, Fig. 14.1, over a field `F`:

* `Matrix.GaussianElimination.Run` bundles the input `A`, the elementary row operations `ops`
  performed in order, and the output `B`;
* `Matrix.GaussianElimination.search` performs the pivot search of steps 3–6 among the rows
  strictly below the current pivot row `r`;
* `Matrix.GaussianElimination.eliminate` performs steps 8–13 on one column: swap the selected row
  into position `r`, scale it to have pivot entry `1`, and clear the rest of the column;
* `Matrix.GaussianElimination.stepColumn` processes one column and `runAux` recurses over the
  columns `0, …, n-1` while the pivot row counter `r` increases exactly when a pivot is found.

The output matrix of a run is `(Matrix.GaussianElimination.rref A).B`, and the performed
operations are available as `(Matrix.GaussianElimination.rref A).ops`.
-/

public section

namespace Matrix.GaussianElimination

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Decidability of `r ≤ ℓ` and of the nonzero entry test for the pivot search. -/
noncomputable instance instDecidableRowNonzero (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (j : Fin n) :
    DecidablePred fun ℓ : Fin m => r ≤ (ℓ : ℕ) ∧ B ℓ j ≠ 0 := by
  intro ℓ
  classical
  exact decidable_of_iff (r ≤ (ℓ : ℕ) ∧ ¬(B ℓ j = 0)) Iff.rfl

/-- The pivot chosen in column `j` when processing the current matrix `B` with pivot row counter `r`
(steps 3–6 of Fig. 14.1): the least row index `ℓ` with `r ≤ ℓ < m` and `B ℓ j ≠ 0`, if any. -/
noncomputable def search (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (j : Fin n) : Option (Fin m) :=
  if h : (Finset.univ.filter (fun ℓ : Fin m => r ≤ (ℓ : ℕ) ∧ B ℓ j ≠ 0)).Nonempty then
    (Finset.univ.filter fun ℓ : Fin m => r ≤ (ℓ : ℕ) ∧ B ℓ j ≠ 0).min' h
  else none

/-- Being the least row below `r` with nonzero entry in column `j` characterizes `search`:
`search B r j = some ℓ` when `B ℓ j ≠ 0`, all rows between `r` and `ℓ` have a zero entry in
column `j`, and `search B r j = none` when no row below `r` has a nonzero entry in column `j`. -/
theorem search_spec (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (j : Fin n) :
    (∀ ℓ, search B r j = some ℓ →
      r ≤ (ℓ : ℕ) ∧ B ℓ j ≠ 0 ∧ ∀ i : Fin m, r ≤ (i : ℕ) → (i : ℕ) < (ℓ : ℕ) → B i j = 0) ∧
    (search B r j = none → ∀ i : Fin m, r ≤ (i : ℕ) → B i j = 0) := sorry

/-- The row `r` of the working index `Fin m`, valid when `r < m`; this is the row `r + 1` in the
source's `1`-based numbering. -/
def rowOfFin (r : ℕ) (hr : r < m) : Fin m := ⟨r, hr⟩

/-- Steps 9–10 of Fig. 14.1: move the pivot row `ℓ` into row `r` and scale row `r` by the inverse of
the pivot entry `B ℓ j`, which has become `B r j` after the swap. -/
def bringPivot (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r < m) (j : Fin n) (ℓ : Fin m)
    (h : B ℓ j ≠ 0) : Matrix (Fin m) (Fin n) F :=
  let C := ElementaryRowOp.act (ElementaryRowOp.swapRows (rowOfFin r hr) ℓ) B
  ElementaryRowOp.act (ElementaryRowOp.scaleRow (rowOfFin r hr) (B ℓ j)⁻¹ (inv_ne_zero h)) C

/-- Steps 11–13 of Fig. 14.1: for every row `i ≠ r`, subtract `C i j` times row `r` from row `i`,
clearing column `j` outside the pivot row. -/
noncomputable def clearColumn (C : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r < m) (j : Fin n) :
    Matrix (Fin m) (Fin n) F :=
  List.foldl (fun (D : Matrix (Fin m) (Fin n) F) (i : Fin m) =>
      if hmem : i = rowOfFin r hr then D
      else ElementaryRowOp.act
        (ElementaryRowOp.addRow i (rowOfFin r hr) hmem (-(D i j))) D)
    C ((Finset.univ : Finset (Fin m)).erase (rowOfFin r hr)).toList

/-- Steps 8–13 of Fig. 14.1: with pivot row `ℓ` found in column `j`, increment the pivot row
counter (the resulting matrix keeps the pivot row at index `r`) and use the pivot `B ℓ j` to put
column `j` in reduced row echelon form. -/
noncomputable def eliminate (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r < m) (j : Fin n) (ℓ : Fin m)
    (h : B ℓ j ≠ 0) : Matrix (Fin m) (Fin n) F :=
  clearColumn (bringPivot B r hr j ℓ h) r hr j

/-- The operations recorded by `eliminate`: the row swap, the scaling by the inverse pivot, and the
row additions of steps 9–13, in order. -/
noncomputable def eliminateOps (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r < m) (j : Fin n) (ℓ : Fin m)
    (h : B ℓ j ≠ 0) : List (ElementaryRowOp (Fin m) F) :=
  let C := ElementaryRowOp.act (ElementaryRowOp.swapRows (rowOfFin r hr) ℓ) B
  let sc : ElementaryRowOp (Fin m) F :=
    ElementaryRowOp.scaleRow (rowOfFin r hr) (B ℓ j)⁻¹ (inv_ne_zero h)
  let D := ElementaryRowOp.act sc C
  List.foldl (fun (acc : List (ElementaryRowOp (Fin m) F)) (i : Fin m) =>
      if hmem : i = rowOfFin r hr then acc
      else acc ++ [ElementaryRowOp.addRow i (rowOfFin r hr) hmem (-(D i j))])
    [ElementaryRowOp.swapRows (rowOfFin r hr) ℓ, sc]
    ((Finset.univ : Finset (Fin m)).erase (rowOfFin r hr)).toList

/-- The fold of the operations recorded by `eliminate` over `B` is the matrix produced by
`eliminate`: clearing a column is the same as applying the recorded row-addition operations. -/
theorem eliminate_eq_eliminateOps (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r < m)
    (j : Fin n) (ℓ : Fin m) (h : B ℓ j ≠ 0) :
    eliminate B r hr j ℓ h = (eliminateOps B r hr j ℓ h).foldl (fun D op => op.act D) B := sorry

/-- A completed run of basic Gaussian elimination: the input `A`, the elementary row operations
performed in order, and the output `B`, together with the law that `B` is the fold of those
operations over `A` (Fig. 14.1: `B ← A`, then the operations, then output `B`). -/
structure Run (m n : ℕ) (F : Type u) [Field F] where
  /-- The input `m × n` matrix `A`. -/
  A : Matrix (Fin m) (Fin n) F
  /-- The elementary row operations performed, in order. -/
  ops : List (ElementaryRowOp (Fin m) F)
  /-- The output `m × n` matrix `B`. -/
  B : Matrix (Fin m) (Fin n) F
  /-- `B` is the input `A` transformed by the operations `ops`, in order. -/
  B_eq : B = ops.foldl (fun C op => op.act C) A

/-- One column of Fig. 14.1 (steps 3–13): with working matrix `B`, pivot row counter `r`, and
accumulated operation list, search column `j` for a pivot; if one is found at row `ℓ`, eliminate
using `ℓ` and advance the counter, otherwise leave the matrix and the counter unchanged. -/
noncomputable def stepColumn (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (j : Fin n) (ops : List (ElementaryRowOp (Fin m) F)) :
    Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F) := by
  classical
  exact if h : r < m then
    match hsearch : search B r j with
    | some ℓ =>
      if hℓ : B ℓ j = 0 then (B, r, ops)
      else (eliminate B r h j ℓ hℓ, r + 1, ops ++ eliminateOps B r h j ℓ hℓ)
    | none => (B, r, ops)
  else (B, r, ops)

/-- The result of `stepColumn` keeps the pivot row counter within `0, …, m`. -/
theorem stepColumn_le (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m) (j : Fin n)
    (ops : List (ElementaryRowOp (Fin m) F)) : (stepColumn B r hr j ops).2.1 ≤ m := sorry

/-- Run the first `j` columns in order, stopping at the width of the matrix. -/
noncomputable def prefixState (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (ops : List (ElementaryRowOp (Fin m) F)) :
    ℕ → {s : Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F) // s.2.1 ≤ m}
  | 0 => ⟨(B, r, ops), hr⟩
  | j + 1 =>
    let s := prefixState B r hr ops j
    if hj : j < n then
      ⟨stepColumn s.val.1 s.val.2.1 s.property ⟨j, hj⟩ s.val.2.2,
        stepColumn_le s.val.1 s.val.2.1 s.property ⟨j, hj⟩ s.val.2.2⟩
    else s

noncomputable def runAux (j : ℕ) (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (ops : List (ElementaryRowOp (Fin m) F)) :
    Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F) :=
  (prefixState B r hr ops j).val

/-- The column loop keeps the pivot row counter within `0, …, m`. -/
theorem runAux_le (j : ℕ) (B : Matrix (Fin m) (Fin n) F) (r : ℕ) (hr : r ≤ m)
    (ops : List (ElementaryRowOp (Fin m) F)) : (runAux j B r hr ops).2.1 ≤ m := sorry

/-- The working matrix, pivot row counter, and operation list produced by the column loop
`runAux n` of Fig. 14.1 (steps 2–13) on the input `A`, with the initial copy `B ← A` of step 1,
pivot counter `r = 0`, and empty operation history. -/
noncomputable def rrefState (A : Matrix (Fin m) (Fin n) F) :
    Matrix (Fin m) (Fin n) F × ℕ × List (ElementaryRowOp (Fin m) F) :=
  runAux n A 0 (Nat.zero_le _) []

/-- The output matrix `B` of the basic Gaussian elimination run of Fig. 14.1 on `A` (step 14):
the final working matrix of the column loop. -/
noncomputable def rrefB (A : Matrix (Fin m) (Fin n) F) : Matrix (Fin m) (Fin n) F :=
  (rrefState A).1

/-- The elementary row operations performed, in order, by the basic Gaussian elimination run of
Fig. 14.1 on `A` (steps 9–13, accumulated over the column loop of step 2). -/
noncomputable def rrefOps (A : Matrix (Fin m) (Fin n) F) : List (ElementaryRowOp (Fin m) F) :=
  (rrefState A).2.2

/-- The run law of Fig. 14.1 for the concrete loop data on `A`: the output `rrefB A` is the
input `A` with the recorded operations `rrefOps A` applied in order. -/
abbrev FoldLaw (A : Matrix (Fin m) (Fin n) F) : Prop :=
  rrefB A = (rrefOps A).foldl (fun C op => op.act C) A

/-- The run law `FoldLaw A` holds for the concrete loop data produced by `runAux n`. -/
theorem foldLaw (A : Matrix (Fin m) (Fin n) F) : FoldLaw A := sorry

/-- The basic Gaussian elimination run of Fig. 14.1 on `A`: it bundles the input `A`, the performed
elementary row operations `rrefOps A` in order, the output matrix `rrefB A`, and the run law
`B_eq`, supplied by the theorem `foldLaw`. -/
noncomputable def rref (A : Matrix (Fin m) (Fin n) F) : Run m n F :=
  ⟨A, rrefOps A, rrefB A, foldLaw A⟩

/-- The completed run `rref A` of Fig. 14.1 is built purely from the concrete data
`rrefOps A` and `rrefB A` of the column loop; downstream users can identify it with its fields
without unfolding the structure. -/
theorem rref_mk (A : Matrix (Fin m) (Fin n) F) :
    rref A = ⟨A, rrefOps A, rrefB A, foldLaw A⟩ := sorry

/-- The pivot list recorded by the basic run on `A`: the columns `k < n` at which the pivot row
counter strictly increases between the loop states `runAux k` and `runAux (k + 1)`. These are the
pivot columns found by the run, in the order they are processed, i.e. the list `(p₁, …, p_r)` of
Remark 14.6.6. -/
noncomputable def pivotList (A : Matrix (Fin m) (Fin n) F) : List ℕ :=
  (List.range n).filterMap (fun k : ℕ =>
    if (runAux k A 0 (Nat.zero_le _) []).2.1 < (runAux (k + 1) A 0 (Nat.zero_le _) []).2.1
      then some k else none)

/-- The input of the run `rref A` is `A` itself (step 1, `B ← A`). -/
theorem rref_A (A : Matrix (Fin m) (Fin n) F) : (rref A).A = A := sorry

/-- The operation history of the run `rref A` is exactly the list `rrefOps A` produced by the
concrete column loop. -/
theorem rref_ops_eq (A : Matrix (Fin m) (Fin n) F) : (rref A).ops = rrefOps A := sorry

/-- The output law of the run `rref A`: the output `B` is the fold of the recorded operations
over the input `A`. -/
theorem rref_B_eq_fold (A : Matrix (Fin m) (Fin n) F) :
    (rref A).B = (rref A).ops.foldl (fun C op => op.act C) A := sorry

/-- The output `B` of a run equals the left product of the matrices of the recorded operations
with the input `A`; consequently `B = X * A` for the invertible product `X` of elementary
matrices. -/
theorem rref_B_eq_prod_mul (A : Matrix (Fin m) (Fin n) F) :
    (rref A).B = ((rref A).ops.reverse.map ElementaryRowOp.toMatrix).prod * A := sorry

end Matrix.GaussianElimination

end
