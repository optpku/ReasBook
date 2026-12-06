/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_2_RowNullSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_2_LastRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_3_RREF
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingRows
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_8_6_RowReduction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Remark_14_7_1_LeadingBasis

/-!
# A basis of the row null space from Gaussian elimination

In the setup `X * A = B`, with `X` an invertible `m × m` matrix and `B` in reduced row echelon
form with pivot sequence `P` of pivot count `r`, the last `m - r` rows of `X` form a basis of the
row null space of `A`, i.e. of `ker λ_A` with `λ_A : v ↦ vA`.

This module owns that basis as data:

* `Ch14.lastRowVec X r i` (owned by `Ch14.Remark_14_7_2_LastRows`): the `i`-th of the last
  `m - r` rows of `X`, i.e. the row `X.row (r + i)`;
* `Ch14.rowNullSpace_eq_of_isUnit_mul`: invariance of the row null space under `X * A = B` with
  `X` a unit;
* `Ch14.lastRowVec_span_eq`: spanning of the last rows of `A`'s row null space;
* `RowReductionSetup.rowNullSpaceBasis`: the resulting
  `Module.Basis (Fin (m - S.pivotCount)) F (rowNullSpace S.A)` for the standing setup `S`;
* the specification companions `RowReductionSetup.rowNullSpaceBasis_apply` and
  `RowReductionSetup.rowNullSpaceBasis_mem`.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-! ### Invariance of the row null space -/

/-- Invariance of the row null space under an invertible change of coordinates: if `X` is a unit
and `X * A = B`, then `ker λ_A = ker λ_B`, because `λ_A = λ_B ∘ (v ↦ vX)` and `v ↦ vX` is
injective. -/
theorem rowNullSpace_eq_of_isUnit_mul {m n : ℕ} {A : Matrix (Fin m) (Fin n) F}
    {X : Matrix (Fin m) (Fin m) F} {B : Matrix (Fin m) (Fin n) F}
    (hX : IsUnit X) (hXA : X * A = B) : rowNullSpace A = rowNullSpace B := sorry

end Ch14

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- The last rows of `X` inside the row null space of `A`, for the standing row-reduction setup
`S : RowReductionSetup F m n` and the pivot count `S.pivotCount` of its reduced row echelon
matrix `S.B`, i.e. the family `i ↦ lastRowVec S.X S.pivotCount i` read in `rowNullSpace S.A`. -/
noncomputable def RowReductionSetup.lastRowsInRowNullSpace (S : RowReductionSetup F m n) :
    Fin (m - S.pivotCount) → rowNullSpace S.A := by
  sorry

/-- The underlying row vector of `RowReductionSetup.lastRowsInRowNullSpace` is the concrete row
`Ch14.lastRowVec S.X S.pivotCount`. -/
theorem RowReductionSetup.lastRowsInRowNullSpace_coe (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) :
    ((S.lastRowsInRowNullSpace i : rowNullSpace S.A) : Fin m → F) =
      lastRowVec S.X S.pivotCount i := sorry

/-- Every one of the last `m - S.pivotCount` rows of `S.X` is annihilated on the right by `S.A`,
i.e. lies in the row null space `ker λ_A`. -/
theorem RowReductionSetup.lastRowVec_mem_rowNullSpace (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) : lastRowVec S.X S.pivotCount i ᵥ* S.A = 0 := sorry

/-- The last `m - S.pivotCount` rows of `S.X`, read inside `rowNullSpace S.A`, span it. -/
theorem RowReductionSetup.lastRowsInRowNullSpace_span_eq (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range S.lastRowsInRowNullSpace) = ⊤ := sorry

/-- The last `m - S.pivotCount` rows of `S.X` span the row null space `ker λ_A` of `S.A`. -/
theorem RowReductionSetup.lastRowVec_span_eq_rowNullSpace (S : RowReductionSetup F m n) :
    Submodule.span F (Set.range (lastRowVec S.X S.pivotCount)) = rowNullSpace S.A := sorry

/-- The bundled basis of the row null space of `S.A`, i.e. of the kernel of `λ_A : v ↦ vA`, given
by the last `m - S.pivotCount` rows of the row-operation matrix `S.X`, where `S.pivotCount` is the
pivot count of the reduced row echelon matrix `S.B` with `S.X * S.A = S.B`. -/
noncomputable def RowReductionSetup.rowNullSpaceBasis (S : RowReductionSetup F m n) :
    Module.Basis (Fin (m - S.pivotCount)) F (rowNullSpace S.A) :=
  Module.Basis.mk (v := S.lastRowsInRowNullSpace) (by sorry) (by sorry)

/-- Specification of `RowReductionSetup.rowNullSpaceBasis`: its `i`-th vector is the row of `S.X`
at position `S.pivotCount + i`. -/
theorem RowReductionSetup.rowNullSpaceBasis_apply (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) :
    ((S.rowNullSpaceBasis i : rowNullSpace S.A) : Fin m → F) =
      lastRowVec S.X S.pivotCount i := sorry

/-- Membership specification of `RowReductionSetup.rowNullSpaceBasis`: every basis vector is
annihilated on the right by `S.A`, i.e. lies in the kernel of `λ_A`. -/
theorem RowReductionSetup.rowNullSpaceBasis_mem (S : RowReductionSetup F m n)
    (i : Fin (m - S.pivotCount)) :
    ((S.rowNullSpaceBasis i : rowNullSpace S.A) : Fin m → F) ᵥ* S.A = 0 := sorry

end Ch14

end
