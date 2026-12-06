/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_PivotList
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_6_1_Extremes
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_8_6_RowReduction

/-!
# Proposition 14.7.2

Shoup, §14.5 "Computing the image and kernel", closing note. In the standing setup of the
preceding material, `F` is a field, `A ∈ F^{m×m}` is square (the source takes `n = m`), `X` is an
invertible `m × m` matrix, `B ∈ F^{m×m}` is in reduced row echelon form, and `X * A = B`. The
pivot count `r` of `B` is the length of a pivot list `l` with `Ch14.IsPivotList B l`.

The source's chain of equivalences is formalized atomically: `A` is invertible (`IsUnit A`) if
and only if the row space `Ch14.rowSpace A` has dimension `m`; this holds if and only if the
pivot count is `r = m`; and in that case `B = 1` and `X = A⁻¹`.
-/

public section

open Matrix

universe u

namespace Ch14

variable {F : Type u} [Field F]

/-- Proposition 14.7.2 (1): a square matrix `A` is invertible if and only if its rank is the
number of rows `m`. -/
theorem isUnit_iff_rank_eq_card {m : ℕ} {A : Matrix (Fin m) (Fin m) F} :
    IsUnit A ↔ Matrix.rank A = m := sorry

/-- Proposition 14.7.2 (2): a square matrix `A` is invertible if and only if its row space has
dimension `m`. -/
theorem finrank_rowSpace_eq_card_iff_isUnit {m : ℕ} {A : Matrix (Fin m) (Fin m) F} :
    Module.finrank F (rowSpace A) = m ↔ IsUnit A := sorry

/-- Proposition 14.7.2 (3): in the square row-reduction setup `S : RowReductionSetup F m m` with
pivot list `l` of `S.B`, the matrix `S.A` is invertible if and only if its pivot count `r` is
`m`, i.e. `l.length = m`. -/
theorem isUnit_iff_pivotLength_eq_card {m : ℕ} (S : RowReductionSetup F m m) {l : List ℕ}
    (hl : IsPivotList S.B l) : IsUnit S.A ↔ l.length = m := sorry

/-- Proposition 14.7.2 (4): in the square row-reduction setup `S` with pivot list `l` of `S.B`,
the row space of `S.A` has dimension `m` if and only if the pivot count is `r = m`. -/
theorem finrank_rowSpace_eq_card_iff_pivotLength_eq_card {m : ℕ}
    (S : RowReductionSetup F m m) {l : List ℕ} (hl : IsPivotList S.B l) :
    Module.finrank F (rowSpace S.A) = m ↔ l.length = m := sorry

/-- Proposition 14.7.2 (5): if a square matrix `B` in reduced row echelon form has a pivot list of
length `m`, then `B` is the identity matrix. This is the source-facing specialization of the
pivot-extremes owner `Ch14.eq_one_of_isReducedRowEchelon_length`. -/
theorem eq_one_of_isPivotList_length_eq_card {m : ℕ} {B : Matrix (Fin m) (Fin m) F}
    {l : List ℕ} (hB : IsReducedRowEchelon B) (hl : IsPivotList B l) (hlen : l.length = m) :
    B = 1 :=
  eq_one_of_isReducedRowEchelon_length hB hl hlen

/-- Proposition 14.7.2 (6): in the setup `X * A = B` with `X` invertible and `B` in reduced row
echelon form, if `B` has a pivot list of length `m`, then `X = A⁻¹`. -/
theorem eq_inv_of_isUnit_mul_of_isPivotList_length_eq_card {m : ℕ}
    {A X B : Matrix (Fin m) (Fin m) F} {l : List ℕ} (hX : IsUnit X)
    (hXA : X * A = B)
    (hl : IsPivotList B l) (hlen : l.length = m) : X = A⁻¹ := sorry

/-- Proposition 14.7.2, unbundled form: in the setup `X * A = B` with `X` invertible and `B` in
reduced row echelon form with pivot list `l`, the matrix `A` is invertible if and only if
`l.length = m`. -/
theorem isUnit_iff_pivotLength_eq_card_of_mul_eq {m : ℕ}
    {A X B : Matrix (Fin m) (Fin m) F} {l : List ℕ} (hX : IsUnit X)
    (hXA : X * A = B) (hl : IsPivotList B l) : IsUnit A ↔ l.length = m := sorry

end Ch14

end
