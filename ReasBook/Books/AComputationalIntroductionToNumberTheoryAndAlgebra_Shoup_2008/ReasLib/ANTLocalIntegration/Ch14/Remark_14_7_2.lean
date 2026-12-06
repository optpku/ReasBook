/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_2_LastRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_2_RowNullSpaceBasis

/-!
# Remark 14.7.2: the last rows of `X` form a basis of the row null space

Shoup, §14.5 "Computing the image and kernel". In the standing environment `RowReductionSetup F m n`
the matrix `A` is `m × n` over a field `F`, `X` is an invertible `m × m` matrix, and `X * A = B` is
in reduced row echelon form with pivot count `r = S.pivotCount`. The remark states that the last
`m - r` rows of `X` form a basis for the row null space `Ch14.rowNullSpace S.A`, the kernel of
`λ_A : v ↦ vA` (`Matrix.vecMulLinear S.A`).
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Remark 14.7.2. In the standing setup `S : RowReductionSetup F m n` (`S.X` invertible,
`S.X * S.A = S.B` with `S.B` in reduced row echelon form and pivot count `r = S.pivotCount`), the
last `m - r` rows of `S.X` form a basis for the row null space of `S.A`, i.e. the kernel of
`λ_A : v ↦ vA`. The basis is bundled as `S.rowNullSpaceBasis`, whose `i`-th vector is the row of
`S.X` at position `r + i` (`lastRowsBasis_rowNullSpace_apply`). -/
noncomputable def RowReductionSetup.lastRowsBasis_rowNullSpace (S : RowReductionSetup F m n) :
    Module.Basis (Fin (m - S.pivotCount)) F (rowNullSpace S.A) :=
  S.rowNullSpaceBasis

/-- Remark 14.7.2, value specification: the `i`-th vector of the basis of last rows is the row of
`S.X` at position `S.pivotCount + i`. -/
theorem RowReductionSetup.lastRowsBasis_rowNullSpace_apply (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) :
    ((S.lastRowsBasis_rowNullSpace i : rowNullSpace S.A) : Fin m → F) =
      lastRowVec S.X S.pivotCount i := sorry

/-- Remark 14.7.2, kernel membership: every vector of the basis of last rows is annihilated on the
right by `S.A`, i.e. lies in the kernel of `λ_A`. -/
theorem RowReductionSetup.lastRowsBasis_rowNullSpace_mem (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) :
    ((S.lastRowsBasis_rowNullSpace i : rowNullSpace S.A) : Fin m → F) ᵥ* S.A = 0 := sorry

/-- Remark 14.7.2, unbundled span: the last `m - r` rows of `S.X` span the row null space of
`S.A`. -/
theorem RowReductionSetup.lastRowsBasis_rowNullSpace_span_eq (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range (lastRowVec S.X S.pivotCount)) = rowNullSpace S.A := sorry

end Ch14

end
