/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_8_6_RowReduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingRows

/-!
# The leading rows of a reduced row echelon matrix form a basis of the row space

In the Gaussian elimination setup `X * A = B`, with `X` invertible and `B` a reduced row echelon
form of `A`, the first `r` rows of `B` form a basis for the row space of `A`. Here `r` is the
pivot count of `B`, extracted from the pivot data of `IsReducedRowEchelon B`.

This module owns the pivot-data projection `RowReductionSetup.pivotData` and the bundled
`Type`-valued basis `RowReductionSetup.leadingRowsBasis :
Module.Basis (Fin S.pivotCount) F (rowSpace S.A)`, its value specification, and the source-facing
companions `leadingRows_formBasis_rowSpace`, `leadingRows_formBasis_linearIndependent`,
`leadingRows_formBasis_span_eq`, and `leadingRows_formBasis_range`. The concrete leading-row family
is the proof-free `Ch14.leadingRowsReduced` from `Ch14.Remark_14_7_1_LeadingRows`.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The reduced row echelon pivot data of a matrix `B`: the pivot count `r ≤ m`, the strictly
increasing pivot map `p : Fin r → Fin n`, and the four defining clauses. This is a named
projection of the source existence in `IsReducedRowEchelon B`, so that the pivot count and pivot
map of a reduced row echelon matrix are available as concrete objects. -/
structure PivotSeq {m n : ℕ} (B : Matrix (Fin m) (Fin n) F) where
  /-- The number `r` of pivots. -/
  count : ℕ
  /-- The bound `r ≤ m`. -/
  count_le : count ≤ m
  /-- The pivot map `p : Fin r → Fin n`. -/
  pivot : Fin count → Fin n
  /-- Pivots are strictly increasing. -/
  strictMono : StrictMono pivot
  /-- Entries of row `i` left of the pivot `p i` vanish. -/
  left_zero : ∀ i : Fin count, ∀ j : Fin n, (j : ℕ) < (pivot i : ℕ) →
    B (Fin.castLE count_le i) j = 0
  /-- Entries of column `p i` above the pivot `(i, p i)` vanish. -/
  above_zero : ∀ i' i : Fin count, (i' : ℕ) < (i : ℕ) → B (Fin.castLE count_le i') (pivot i) = 0
  /-- Each pivot entry is `1`. -/
  pivot_eq_one : ∀ i : Fin count, B (Fin.castLE count_le i) (pivot i) = 1
  /-- Rows of index at least `r` vanish. -/
  zero_below : ∀ i : Fin m, count ≤ (i : ℕ) → ∀ j : Fin n, B i j = 0

/-- The pivot data of a reduced row echelon matrix `B`, as used by the row-reduction setup: a
choice of pivot count `r ≤ m`, pivot map `p : Fin r → Fin n`, and the defining clauses.
Existence of such data is the RREF pivot fact; it is the source of the pivot count `r` in
Remark 14.7.1. -/
theorem PivotSeq.exists_of_isReducedRowEchelon {m n : ℕ} {B : Matrix (Fin m) (Fin n) F}
    (hB : IsReducedRowEchelon B) : ∃ Q : PivotSeq B, True := sorry

/-- There exists pivot data for a reduced row echelon matrix `B`; this is the `Prop`-valued form
of `PivotSeq.exists_of_isReducedRowEchelon` used to choose the pivot count `r`. -/
theorem PivotSeq.nonempty_of_isReducedRowEchelon {m n : ℕ} {B : Matrix (Fin m) (Fin n) F}
    (hB : IsReducedRowEchelon B) : Nonempty (PivotSeq B) := sorry

end Ch14

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- The pivot data of the reduced row echelon matrix `S.B` in the row-reduction setup: a choice of
pivot count `r ≤ m`, pivot map `p : Fin r → Fin n`, and the four defining clauses. -/
noncomputable def RowReductionSetup.pivotData (S : RowReductionSetup F m n) : PivotSeq S.B :=
  Classical.choice (PivotSeq.nonempty_of_isReducedRowEchelon S.isReducedRowEchelon_B)

/-- The pivot count `r` of the reduced row echelon matrix `S.B`: the number of nonzero rows, i.e.
the number of leading rows in Remark 14.7.1. -/
noncomputable def RowReductionSetup.pivotCount (S : RowReductionSetup F m n) : ℕ :=
  (S.pivotData).count

/-- The pivot count of `S.B` is at most the number `m` of rows. -/
theorem RowReductionSetup.pivotCount_le (S : RowReductionSetup F m n) : S.pivotCount ≤ m :=
  (S.pivotData).count_le

/-- The pivot map of the reduced row echelon matrix `S.B`: a strictly increasing map
`Fin S.pivotCount → Fin n` sending `i` to the column of the `i`-th pivot. -/
noncomputable def RowReductionSetup.pivotMap (S : RowReductionSetup F m n) :
    Fin S.pivotCount → Fin n :=
  (S.pivotData).pivot

/-- The pivot map of `S.B` is strictly increasing. -/
theorem RowReductionSetup.strictMono_pivotMap (S : RowReductionSetup F m n) :
    StrictMono S.pivotMap :=
  (S.pivotData).strictMono

/-- The concrete family of leading rows of `S.B`, indexed by the pivot count of `S.B`. -/
noncomputable def RowReductionSetup.leadingRows (S : RowReductionSetup F m n) :
    Fin S.pivotCount → (Fin n → F) :=
  leadingRowsReduced S.B S.pivotCount_le

/-- The leading rows of the reduced row echelon matrix `S.B` are linearly independent. -/
theorem RowReductionSetup.leadingRows_linearIndependent (S : RowReductionSetup F m n) :
    LinearIndependent F S.leadingRows := sorry

/-- The leading rows of the reduced row echelon matrix `S.B` span the row space of `S.A`. -/
theorem RowReductionSetup.leadingRows_span_eq (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range S.leadingRows) = rowSpace S.A := sorry

/-- The bundled basis of the row space of `S.A` given by the first `r` rows of `S.B`, where
`r = S.pivotCount` is the pivot count of `S.B`. -/
noncomputable def RowReductionSetup.leadingRowsBasis (S : RowReductionSetup F m n) :
    Module.Basis (Fin S.pivotCount) F (rowSpace S.A) :=
  (Module.Basis.span S.leadingRows_linearIndependent).map
    (LinearEquiv.ofEq _ _ S.leadingRows_span_eq)

/-- Specification of `RowReductionSetup.leadingRowsBasis`: its `i`-th vector, inside
`rowSpace S.A`, is the concrete leading row `S.leadingRows i` of `S.B`. -/
theorem RowReductionSetup.leadingRowsBasis_apply (S : RowReductionSetup F m n)
    (i : Fin S.pivotCount) :
    ((S.leadingRowsBasis i : rowSpace S.A) : Fin n → F) = S.leadingRows i := sorry

end Ch14

end
