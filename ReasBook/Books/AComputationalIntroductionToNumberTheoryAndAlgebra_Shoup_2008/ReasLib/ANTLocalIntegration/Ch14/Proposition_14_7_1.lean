/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingBasis
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Notation_14_7_1

/-!
# Proposition 14.7.1: the row space of a reduced row echelon form has dimension `r`

Shoup, §14.8 "Computing the image and kernel". In the Gaussian elimination setup `X * A = B`
with `X` invertible and `B` reduced row echelon with pivot count `r = S.pivotCount`, the rows
`1, …, r` of `B`, i.e. the concrete family `S.leadingRows`, form a basis for the row space of
`B`; hence the row space of `B`, and that of `A` (by `rowSpace_mul_eq_of_isUnit`), has dimension
`r`.

The reusable basis of `rowSpace S.A` is owned by `Ch14.RowReductionSetup.leadingRowsBasis`; this
module only transports it to `rowSpace S.B` and records the dimension consequences.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Proposition 14.7.1 (1). In the row reduction setup `S : RowReductionSetup F m n`, the rows
`1, …, r` of `B` (the concrete family `S.leadingRows`, indexed by `i : Fin S.pivotCount`) form a
basis for the row space of `B`. -/
noncomputable def leadingRows_basis_rowSpace_B (S : RowReductionSetup F m n) :
    Module.Basis (Fin S.pivotCount) F (rowSpace S.B) :=
  let e : rowSpace S.A ≃ₗ[F] rowSpace S.B :=
    LinearEquiv.ofEq _ _
      ((rowSpace_mul_eq_of_isUnit S.X S.A S.isUnit_X).symm.trans (congrArg rowSpace S.mul_eq))
  S.leadingRowsBasis.map e

/-- Proposition 14.7.1 (2). In the row reduction setup `S : RowReductionSetup F m n`, the row
space of the reduced row echelon form `B` has dimension `r`, the pivot count of `B`. -/
theorem finrank_rowSpace_B_eq_pivotCount (S : RowReductionSetup F m n) :
    Module.finrank F (rowSpace S.B) = S.pivotCount :=
  sorry

/-- Proposition 14.7.1 (3). In the row reduction setup `S : RowReductionSetup F m n`, the row
space of `A` has dimension `r`, the pivot count of `B`, since `rowSpace B = rowSpace A`. -/
theorem finrank_rowSpace_A_eq_pivotCount (S : RowReductionSetup F m n) :
    Module.finrank F (rowSpace S.A) = S.pivotCount :=
  sorry

end Ch14

end
