/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_3_ElementaryRowOp

open Matrix

/-!
# Rows untouched by a completed Gaussian elimination step

The basic algorithm of Fig. 14.1 only ever swaps or scales rows `r, …, m - 1` and adds multiples
of row `r` to the other rows. Consequently a step of the algorithm applied in a state in which the
rows `0, …, r - 1` already form the completed pivot rows leaves those rows unchanged, hence leaves
the completed pivot columns unchanged. This module owns the reusable entrywise law
`Matrix.ElementaryRowOp.preservesRow` for one row operation, its per-constructor and
index-threshold variants, and its closedness under folding; the source-facing consequences for
`stepColumn`, `runAux` and `rref` live in `Ch14.Remark_14_6_6`.
-/

public section

namespace Matrix.ElementaryRowOp

/-- The elementary row operation `op` sends the matrix `B` to `C` while leaving the row `i`
unchanged: every entry of row `i` is the same in `B` and in `C`. -/
def preservesRow {I J R : Type*} [CommRing R] [DecidableEq I] (_op : ElementaryRowOp I R)
    (i : I) (B C : Matrix I J R) : Prop :=
  ∀ j : J, C i j = B i j

/-- Specification of `preservesRow`: `op` leaves the row `i` of `B` unchanged exactly when its
action sends every entry of row `i` to itself. -/
theorem preservesRow_iff {I J R : Type*} [CommRing R] [DecidableEq I]
    (op : ElementaryRowOp I R) (i : I) (B C : Matrix I J R) :
    preservesRow op i B C ↔ ∀ j : J, C i j = B i j := sorry

/-- A row swap fixes every row other than the two swapped rows. -/
theorem preservesRow_swapRows {I J R : Type*} [CommRing R] [DecidableEq I]
    {a b i : I} (hai : a ≠ i) (hbi : b ≠ i) (B : Matrix I J R) :
    preservesRow (swapRows a b) i B (act (swapRows a b) B) := sorry

/-- Multiplying the nonzero row `t` by a nonzero scalar fixes every other row. -/
theorem preservesRow_scaleRow {I J R : Type*} [CommRing R] [DecidableEq I]
    {t i : I} (hti : t ≠ i) (a : R) (ha : a ≠ 0) (B : Matrix I J R) :
    preservesRow (scaleRow t a ha) i B (act (scaleRow t a ha) B) := sorry

/-- Adding a multiple of row `j` to the different row `t` fixes every row other than `t`. -/
theorem preservesRow_addRow {I J R : Type*} [CommRing R] [DecidableEq I]
    {t j i : I} (htj : t ≠ j) (hti : t ≠ i) (c : R) (B : Matrix I J R) :
    preservesRow (addRow t j htj c) i B (act (addRow t j htj c) B) := sorry

/-- A row swap of two rows whose row indices are at least `r` keeps every row whose row index is
below `r` fixed, where the row index of a row `i` is its natural-number coordinate `idx i`. -/
theorem preservesRow_swapRows_idx {I J R : Type*} [CommRing R] [DecidableEq I]
    {a b i : I} {r : ℕ} (idx : I → ℕ) (ha : r ≤ idx a) (hb : r ≤ idx b) (hi : idx i < r)
    (B : Matrix I J R) :
    preservesRow (swapRows a b) i B (act (swapRows a b) B) := sorry

/-- Scaling a row whose row index is at least `r` keeps every row whose row index is below `r`
fixed, where the row index of a row `i` is its natural-number coordinate `idx i`. -/
theorem preservesRow_scaleRow_idx {I J R : Type*} [CommRing R] [DecidableEq I]
    {t i : I} {r : ℕ} (idx : I → ℕ) (ht : r ≤ idx t) (hi : idx i < r) (a : R) (ha : a ≠ 0)
    (B : Matrix I J R) :
    preservesRow (scaleRow t a ha) i B (act (scaleRow t a ha) B) := sorry

/-- Adding a multiple of a row whose row index is at least `r` to a different row whose row
index is at least `r` keeps every row whose row index is below `r` fixed; this is the case of the
clearing step of Fig. 14.1. -/
theorem preservesRow_addRow_idx {I J R : Type*} [CommRing R] [DecidableEq I]
    {t j i : I} {r : ℕ} (idx : I → ℕ) (htj : t ≠ j) (ht : r ≤ idx t) (hj : r ≤ idx j)
    (hi : idx i < r) (c : R) (B : Matrix I J R) :
    preservesRow (addRow t j htj c) i B (act (addRow t j htj c) B) := sorry

/-- Folding a list of row operations leaves the row `i` entrywise unchanged if each step of the
fold leaves it unchanged. -/
theorem foldl_preservesRow {I J R : Type*} [CommRing R] [DecidableEq I]
    (ops : List (ElementaryRowOp I R)) (i : I) (B : Matrix I J R)
    (h : ∀ op ∈ ops, ∀ D : Matrix I J R, preservesRow op i D (act op D)) :
    ∀ j : J, ops.foldl (fun D op => op.act D) B i j = B i j := sorry

/-- Folding a list of operations keeps every entry in the rows whose row index `idx i` is below
`r` fixed if each step of the fold does; this is the composition law for one elimination step of
Fig. 14.1. -/
theorem foldl_preservesRowsBelow {I J R : Type*} [CommRing R] [DecidableEq I]
    (ops : List (ElementaryRowOp I R)) (B : Matrix I J R) (idx : I → ℕ) (r : ℕ)
    (h : ∀ op ∈ ops, ∀ D : Matrix I J R, ∀ i : I, idx i < r → preservesRow op i D (act op D)) :
    ∀ i : I, idx i < r → ∀ j : J, ops.foldl (fun D op => op.act D) B i j = B i j := sorry

end Matrix.ElementaryRowOp

namespace Matrix.GaussianElimination

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Agreement of two matrices on a set of rows and the columns below a bound: `C` and `B` have the
same entries in every row `i` with `idx i < r` and every column index strictly below `j`. -/
def AgreesOnRowsBelow {m n : ℕ} {F : Type*} (B C : Matrix (Fin m) (Fin n) F) (idx : Fin m → ℕ)
    (r j : ℕ) : Prop :=
  ∀ (i : Fin m), idx i < r → ∀ (b : Fin n), (b : ℕ) < j → C i b = B i b

/-- Specification of `AgreesOnRowsBelow`, unfolding the entrywise condition. -/
theorem agreesOnRowsBelow_iff {B C : Matrix (Fin m) (Fin n) F} (idx : Fin m → ℕ) (r j : ℕ) :
    AgreesOnRowsBelow B C idx r j ↔
      ∀ (i : Fin m), idx i < r → ∀ (b : Fin n), (b : ℕ) < j → C i b = B i b := sorry

/-- `AgreesOnRowsBelow` is reflexive: every matrix agrees with itself. -/
theorem agreesOnRowsBelow_refl (B : Matrix (Fin m) (Fin n) F) (idx : Fin m → ℕ) (r j : ℕ) :
    AgreesOnRowsBelow B B idx r j := sorry

/-- `AgreesOnRowsBelow` is transitive in its two matrix arguments. -/
theorem agreesOnRowsBelow_trans {B C D : Matrix (Fin m) (Fin n) F} (idx : Fin m → ℕ) (r j : ℕ)
    (hBC : AgreesOnRowsBelow B C idx r j) (hCD : AgreesOnRowsBelow C D idx r j) :
    AgreesOnRowsBelow B D idx r j := sorry

/-- Every elementary row operation available to Fig. 14.1 fixes each row whose index is below `r`,
provided every row it moves, scales, or reaches has index at least `r`. In a state whose first `r`
rows are the completed pivot rows this is the row-accessibility law behind the invariance of the
completed pivot columns. -/
theorem rowOp_preservesRowsBelow {r : ℕ} (op : ElementaryRowOp (Fin m) F) (D : Matrix (Fin m) (Fin n) F)
    (hr : r ≤ m) (i : Fin m) (hi : (i : ℕ) < r)
    (ht : match op with
      | .swapRows a b => r ≤ a.val ∧ r ≤ b.val
      | .scaleRow a _ _ => r ≤ a.val
      | .addRow a _ _ _ => r ≤ a.val) :
    ElementaryRowOp.preservesRow op i D (op.act D) := sorry

end Matrix.GaussianElimination

end
