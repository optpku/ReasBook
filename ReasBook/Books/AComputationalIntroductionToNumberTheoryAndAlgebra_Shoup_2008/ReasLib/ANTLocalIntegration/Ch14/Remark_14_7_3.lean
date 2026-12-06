/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_8_6_RowReduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Proposition_14_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Proposition_14_7_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_5_2

/-!
# Remark 14.7.3: invertibility in the square Gaussian elimination setup

Shoup, §14.5 "Computing the image and kernel": in the setup `X * A = B` with `X` invertible and
`B` in reduced row echelon form with pivot count `r`, if `A` is square (`m = n`) then `A` is
invertible (i.e. `λ_A` is an isomorphism) exactly when `r = m`; in that case `X` is the inverse of
`A`.

The setup is the existing chapter owner `Ch14.RowReductionSetup`, imported directly from its
owner module without a dedicated setup sibling. The source's square hypothesis `m = n` is encoded
in the indices by writing `S : RowReductionSetup F m m`, `S.pivotCount = m` is the full pivot count
`r = m`, and `λ_A` acts on row vectors by `v ᵥ* S.A`. The clauses are split into separate
declarations.
-/

public section

open Matrix

universe u

namespace Ch14

variable {F : Type u} [Field F]

/-- Remark 14.7.3 (1). In the square case `m = n`, the matrix `A` of the Gaussian elimination setup
`X * A = B` is invertible if and only if the pivot count `r` of its reduced row echelon form `B`
is `m`, i.e. `S.pivotCount = m` holds. -/
theorem RowReductionSetup.isUnit_iff_pivotFull {m : ℕ} (S : RowReductionSetup F m m) :
    IsUnit S.A ↔ S.pivotCount = m :=
  sorry

/-- Remark 14.7.3 (2). In the square case `m = n` with full pivot count `r = m`, i.e. under the
hypothesis `S.pivotCount = m`, the row-operation matrix `X` of the setup `X * A = B` is the inverse
of `A`, i.e. the matrix of `λ_A⁻¹` in the standard basis. -/
theorem RowReductionSetup.inverse_of_pivotFull {m : ℕ} (S : RowReductionSetup F m m)
    (hfull : S.pivotCount = m) : S.X = S.A⁻¹ :=
  sorry

/-- Companion bridge: for the square matrix `S.A` of the setup, the canonical column-vector map
`Matrix.toLin' S.A` (i.e. `v ↦ S.A *ᵥ v`) is bijective exactly when `S.A` is invertible. This is
not the source's row map `λ_A = S.A.vecMulLinear`, for which no verified bijectivity anchor is
currently available; it is recorded here as a companion translation of invertibility. -/
theorem RowReductionSetup.toLin'_bijective_iff_isUnit
    {m : ℕ} (S : RowReductionSetup F m m) :
    Function.Bijective (Matrix.toLin' S.A) ↔ IsUnit S.A :=
  (Module.End.isUnit_iff (Matrix.toLin' S.A)).symm.trans Matrix.isUnit_toLin'_iff

/-- Companion bridge: `A` is invertible exactly when `Matrix.rank A = m`, the dimension of the
row space of `A` read as its number of rows. -/
theorem RowReductionSetup.isUnit_iff_rank_eq_card {m : ℕ} (S : RowReductionSetup F m m) :
    IsUnit S.A ↔ S.A.rank = m :=
  Ch14.isUnit_iff_rank_eq_card

/-- Bottom-up bridge: the rank of an `m × n` matrix `A` is the number of rows `m` exactly when
its row space has dimension `m`. -/
theorem rank_eq_card_iff_rowSpace_finrank_eq_card {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    A.rank = m ↔ Module.finrank F (rowSpace A) = m :=
  (Ch14.finrank_rowSpace A).symm ▸ Iff.rfl

/-- Companion bridge: the row space of `A` has dimension `m` exactly when `A` is invertible. -/
theorem RowReductionSetup.rowSpace_finrank_eq_rows_iff_isUnit {m : ℕ}
    (S : RowReductionSetup F m m) : Module.finrank F (rowSpace S.A) = m ↔ IsUnit S.A :=
  (S.isUnit_iff_rank_eq_card.trans (rank_eq_card_iff_rowSpace_finrank_eq_card S.A)).symm

/-- Companion bridge: the row space of `A` has dimension `m` exactly when the pivot count of `B`
is `m`. -/
theorem RowReductionSetup.rowSpace_finrank_eq_rows_iff_pivotFull {m : ℕ}
    (S : RowReductionSetup F m m) : Module.finrank F (rowSpace S.A) = m ↔ S.pivotCount = m :=
  S.rowSpace_finrank_eq_rows_iff_isUnit.trans S.isUnit_iff_pivotFull

theorem RowReductionSetup.rowMap_bijective_iff_isUnit {m : ℕ}
    (S : RowReductionSetup F m m) :
    Function.Bijective (fun v : Fin m → F ↦ v ᵥ* S.A) ↔ IsUnit S.A := by
  sorry

end Ch14

end
