/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingBasis

/-!
# Remark 14.7.1: the leading rows of a reduced row echelon matrix form a basis of the row space

Shoup, §14.5 "Computing the image and kernel". In the Gaussian elimination setup `X * A = B`, with
`X` invertible and `B` a reduced row echelon form of `A` with pivot count `r`, the first `r` rows of
`B` form a basis for the row space of `A`, i.e. for the image of the row-vector map
`λ_A : F^{1×m} → F^{1×n}`, `v ↦ vA`.

The labeled bundled `Type`-valued owner is
`Ch14.RowReductionSetup.leadingRows_basis_rowSpace :
Module.Basis (Fin S.pivotCount) F (rowSpace S.A)`, reusing the concrete leading rows
`S.leadingRows` of `Ch14.Remark_14_7_1_LeadingBasis`; its `i`-th vector is `S.leadingRows i`.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

namespace RowReductionSetup

/-- Remark 14.7.1. In the row-reduction setup `X * A = B`, with `X` invertible and `B` a reduced
row echelon form of `A`, let `r` be the pivot count of `B`, realized here as `S.pivotCount`
(the pivot count carried by the chosen pivot sequence of `S.B`). Then the first `r` rows of `B`
form a basis for the row space of `A`, i.e. the image of the row-vector map
`λ_A = Matrix.vecMulLinear A`, `v ↦ vA`. The basis is bundled as an explicit
`Module.Basis` value; its `i`-th vector is `S.leadingRows i`. -/
noncomputable def leadingRows_basis_rowSpace (S : RowReductionSetup F m n) :
    Module.Basis (Fin S.pivotCount) F (rowSpace S.A) :=
  S.leadingRowsBasis

/-- Specification of `leadingRows_basis_rowSpace`: its `i`-th basis vector, seen inside
`rowSpace S.A`, is the concrete leading row `S.leadingRows i` of `B`. -/
theorem leadingRows_basis_rowSpace_apply (S : RowReductionSetup F m n)
    (i : Fin S.pivotCount) :
    ((S.leadingRows_basis_rowSpace i : rowSpace S.A) : Fin n → F) = S.leadingRows i :=
  S.leadingRowsBasis_apply i

/-- Remark 14.7.1 (1). The first `r` rows of the reduced row echelon matrix `B` are linearly
independent over `F`. -/
theorem leadingRows_basis_rowSpace_linearIndependent (S : RowReductionSetup F m n) :
    LinearIndependent F S.leadingRows :=
  S.leadingRows_linearIndependent

/-- Remark 14.7.1 (2). The first `r` rows of the reduced row echelon matrix `B` span the row space
of `A`. -/
theorem span_leadingRows_basis_rowSpace (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range S.leadingRows) = rowSpace S.A :=
  S.leadingRows_span_eq

/-- Remark 14.7.1, "image of `λ_A`" reading: the first `r` rows of `B` span the image of the
row-vector map `λ_A = Matrix.vecMulLinear A`, `v ↦ vA`. -/
theorem span_leadingRows_basis_rowSpace_range (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range S.leadingRows) = LinearMap.range S.A.vecMulLinear :=
  S.leadingRows_span_eq.trans (rowSpace_eq_range_vecMulLinear S.A)

end RowReductionSetup

end Ch14

end
