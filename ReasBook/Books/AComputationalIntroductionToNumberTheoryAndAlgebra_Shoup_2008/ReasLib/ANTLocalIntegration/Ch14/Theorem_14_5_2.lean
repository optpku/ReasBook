/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch14.Definition_14_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Theorem_14_5_1
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Algebra.Group.Invertible.Basic

/-!
# Theorem 14.5.2: invertibility versus row and column bases

Shoup, §14.3 "The inverse of a matrix", Theorem 14.6 (pipeline label Theorem 14.5.2; the
pipeline label is preserved verbatim below). For a commutative ring `R` and `A : R^{n×n}` with
`n` a finite index type, the following are equivalent:

(i) `A` is invertible, i.e. `Ch14.IsInvertibleMatrix A`;
(ii) the family of rows `Row_i A` is a basis of `R^{1×n}`;
(iii) the family of columns `Col_j A` is a basis of `R^{n×1}`.

Row vectors `R^{1×n}` are the function space `n → R`, and the row family is `A.row : n → (n → R)`;
column vectors `R^{n×1}` are also represented by `n → R`, with column family `A.col`. "Is a
basis" is the conjunction of linear independence and spanning, exactly as in the source proof
(`λ_A` injective ⇔ rows independent, `λ_A` surjective ⇔ rows span, `λ_A` bijective ⇔ `A`
invertible; the column case follows by transpose). The spanning condition is stated in span form
`Submodule.span R (Set.range A.row) = ⊤`, so the bundled `Module.Basis` views `rowsBasis` and
`colsBasis` apply directly; the range form `LinearMap.range A.vecMulLinear = ⊤` is connected to it
by `vecMulLinear_range_eq_top_iff_rowSpan` and its column analogue.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n]
section

variable [DecidableEq n]

/-- Theorem 14.5.2, condition (ii) of the source: the family of rows `Row_i A` is a basis of the
row space `R^{1×n} = n → R`, i.e. it is linearly independent and spans. -/
def IsRowBasis (A : Matrix n n R) : Prop :=
  LinearIndependent R A.row ∧ Submodule.span R (Set.range A.row) = ⊤

/-- Theorem 14.5.2, condition (iii) of the source: the family of columns `Col_j A` is a basis of
the column space `R^{n×1} = n → R`, i.e. it is linearly independent and spans. -/
def IsColBasis (A : Matrix n n R) : Prop :=
  LinearIndependent R A.col ∧ Submodule.span R (Set.range A.col) = ⊤

/-- The row map `λ_A` has full range exactly when the rows of `A` span `R^{1×n}`, by the identity
`LinearMap.range A.vecMulLinear = Submodule.span R (Set.range A.row)`. -/
theorem vecMulLinear_range_eq_top_iff_rowSpan (A : Matrix n n R) :
    LinearMap.range A.vecMulLinear = ⊤ ↔ Submodule.span R (Set.range A.row) = ⊤ := by rw [range_vecMulLinear]

/-- The column map `x ↦ A x` has full range exactly when the columns of `A` span `R^{n×1}`, by the
identity `LinearMap.range A.mulVecLin = Submodule.span R (Set.range A.col)`. -/
theorem mulVecLin_range_eq_top_iff_colSpan (A : Matrix n n R) :
    LinearMap.range A.mulVecLin = ⊤ ↔ Submodule.span R (Set.range A.col) = ⊤ := by rw [Matrix.range_mulVecLin]

/-- The rows of `A` are linearly independent exactly when the row map `λ_A : v ↦ vA` is
injective. -/
theorem row_linearIndependent_iff_vecMul_injective (A : Matrix n n R) :
    LinearIndependent R A.row ↔ Function.Injective A.vecMul := by exact Matrix.vecMul_injective_iff.symm

/-- The columns of `A` are linearly independent exactly when the column map `x ↦ A x` is
injective. -/
theorem col_linearIndependent_iff_mulVec_injective (A : Matrix n n R) :
    LinearIndependent R A.col ↔ Function.Injective A.mulVec := by exact Matrix.mulVec_injective_iff.symm

/-- Transpose transport for condition (ii) ↔ (iii): the rows of `Aᵀ` form a basis of `R^{1×n}`
exactly when the columns of `A` do. -/
theorem isRowBasis_transpose_iff_isColBasis (A : Matrix n n R) :
    IsRowBasis Aᵀ ↔ IsColBasis A := by simp [IsRowBasis, IsColBasis, Matrix.row_transpose]

/-- Transpose transport for condition (iii) ↔ (ii): the columns of `Aᵀ` form a basis of `R^{n×1}`
exactly when the rows of `A` do. -/
theorem isColBasis_transpose_iff_isRowBasis (A : Matrix n n R) :
    IsColBasis Aᵀ ↔ IsRowBasis A := by simp [IsRowBasis, IsColBasis, Matrix.col_transpose]

/-- Theorem 14.5.2, direction (i) → (ii): an invertible matrix has linearly independent rows. -/
theorem linearIndependent_rows_of_isInvertibleMatrix {A : Matrix n n R}
    (hA : IsInvertibleMatrix A) : LinearIndependent R A.row := by
      change (∃ B : Matrix n n R, B * A = 1 ∧ A * B = 1) at hA
      obtain ⟨B, hBA, hAB⟩ := hA
      exact (row_linearIndependent_iff_vecMul_injective A).2
        (Matrix.toLinearEquivRight'OfInv hBA hAB).injective

/-- Theorem 14.5.2, direction (i) → (ii): an invertible matrix has spanning rows, i.e. the row map
`λ_A` is surjective. -/
theorem rowSpan_eq_top_of_isInvertibleMatrix {A : Matrix n n R} (hA : IsInvertibleMatrix A) :
    Submodule.span R (Set.range A.row) = ⊤ := by
      change (∃ B : Matrix n n R, B * A = 1 ∧ A * B = 1) at hA
      obtain ⟨B, hBA, hAB⟩ := hA
      exact (vecMulLinear_range_eq_top_iff_rowSpan A).1
        (LinearMap.range_eq_top.2 (Matrix.toLinearEquivRight'OfInv hBA hAB).surjective)

/-- Theorem 14.5.2, direction (i) → (iii): an invertible matrix has linearly independent
columns. -/
theorem linearIndependent_cols_of_isInvertibleMatrix {A : Matrix n n R}
    (hA : IsInvertibleMatrix A) : LinearIndependent R A.col := by
      have hT : IsInvertibleMatrix Aᵀ := by
        change (∃ B : Matrix n n R, B * A = 1 ∧ A * B = 1) at hA
        obtain ⟨B, hBA, hAB⟩ := hA
        refine ⟨Bᵀ, ?_, ?_⟩
        · simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hAB
        · simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hBA
      rw [← Matrix.row_transpose]
      exact linearIndependent_rows_of_isInvertibleMatrix hT

/-- Theorem 14.5.2, direction (i) → (iii): an invertible matrix has spanning columns, i.e. the
column map `x ↦ A x` is surjective. -/
theorem colSpan_eq_top_of_isInvertibleMatrix {A : Matrix n n R} (hA : IsInvertibleMatrix A) :
    Submodule.span R (Set.range A.col) = ⊤ := by
      have hT : IsInvertibleMatrix Aᵀ := by
        change (∃ B : Matrix n n R, B * A = 1 ∧ A * B = 1) at hA
        obtain ⟨B, hBA, hAB⟩ := hA
        refine ⟨Bᵀ, ?_, ?_⟩
        · simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hAB
        · simpa only [Matrix.transpose_mul, Matrix.transpose_one] using congrArg Matrix.transpose hBA
      rw [← Matrix.row_transpose]
      exact rowSpan_eq_top_of_isInvertibleMatrix hT

/-- Theorem 14.5.2, direction (i) → (ii), bundled: an invertible matrix has a basis of `R^{1×n}`
given by its rows. -/
theorem isRowBasis_of_isInvertibleMatrix {A : Matrix n n R} (hA : IsInvertibleMatrix A) :
    IsRowBasis A := by exact ⟨linearIndependent_rows_of_isInvertibleMatrix hA, rowSpan_eq_top_of_isInvertibleMatrix hA⟩

/-- Theorem 14.5.2, direction (i) → (iii), bundled: an invertible matrix has a basis of `R^{n×1}`
given by its columns. -/
theorem isColBasis_of_isInvertibleMatrix {A : Matrix n n R} (hA : IsInvertibleMatrix A) :
    IsColBasis A := by exact ⟨linearIndependent_cols_of_isInvertibleMatrix hA, colSpan_eq_top_of_isInvertibleMatrix hA⟩

/-- Theorem 14.5.2, direction (ii) → (i): if the rows of `A` form a basis of `R^{1×n}`, then `A`
is invertible. -/
theorem isInvertibleMatrix_of_isRowBasis {A : Matrix n n R} (h : IsRowBasis A) :
    IsInvertibleMatrix A := by
      have hb : Function.Bijective A.vecMulLinear :=
        ⟨(row_linearIndependent_iff_vecMul_injective A).1 h.1,
          LinearMap.range_eq_top.1 ((vecMulLinear_range_eq_top_iff_rowSpan A).2 h.2)⟩
      let e := LinearEquiv.ofBijective A.vecMulLinear hb
      let B := LinearMap.toMatrixRight' (e.symm : (n → R) →ₗ[R] n → R)
      have hB : B.toLinearMapRight' = (e.symm : (n → R) →ₗ[R] n → R) :=
        LinearEquiv.symm_apply_apply _ _
      refine ⟨B, ?_, ?_⟩
      · apply Matrix.toLinearMapRight'.injective
        rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one, hB]
        apply LinearMap.ext
        exact e.apply_symm_apply
      · apply Matrix.toLinearMapRight'.injective
        rw [Matrix.toLinearMapRight'_mul, Matrix.toLinearMapRight'_one, hB]
        apply LinearMap.ext
        exact e.symm_apply_apply

/-- Theorem 14.5.2, direction (iii) → (i): if the columns of `A` form a basis of `R^{n×1}`, then
`A` is invertible. -/
theorem isInvertibleMatrix_of_isColBasis {A : Matrix n n R} (h : IsColBasis A) :
    IsInvertibleMatrix A := by
      have hT : IsInvertibleMatrix Aᵀ :=
        isInvertibleMatrix_of_isRowBasis ((isRowBasis_transpose_iff_isColBasis A).2 h)
      change (∃ B : Matrix n n R, B * Aᵀ = 1 ∧ Aᵀ * B = 1) at hT
      obtain ⟨B, hBA, hAB⟩ := hT
      refine ⟨Bᵀ, ?_, ?_⟩
      · simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_transpose] using congrArg Matrix.transpose hAB
      · simpa only [Matrix.transpose_mul, Matrix.transpose_one, Matrix.transpose_transpose] using congrArg Matrix.transpose hBA

/-- Theorem 14.5.2 (1). Over a commutative ring `R`, a square matrix `A : R^{n×n}` is invertible
if and only if its rows `Row_i A` form a basis of `R^{1×n}`. -/
theorem isInvertibleMatrix_iff_isRowBasis {A : Matrix n n R} :
    IsInvertibleMatrix A ↔ IsRowBasis A := by exact ⟨isRowBasis_of_isInvertibleMatrix, isInvertibleMatrix_of_isRowBasis⟩

/-- Theorem 14.5.2 (2). Over a commutative ring `R`, a square matrix `A : R^{n×n}` is invertible
if and only if its columns `Col_j A` form a basis of `R^{n×1}`. -/
theorem isInvertibleMatrix_iff_isColBasis {A : Matrix n n R} :
    IsInvertibleMatrix A ↔ IsColBasis A := by exact ⟨isColBasis_of_isInvertibleMatrix, isInvertibleMatrix_of_isColBasis⟩

/-- The bundled basis of `R^{1×n} = n → R` formed by the rows of `A`, when the rows are linearly
independent and spanning. -/
noncomputable def rowsBasis [DecidableEq n] (A : Matrix n n R) (hind : LinearIndependent R A.row)
    (hspan : Submodule.span R (Set.range A.row) = ⊤) : Module.Basis n R (n → R) :=
  Module.Basis.mk hind (ge_of_eq hspan)

/-- The bundled basis of `R^{n×1} = n → R` formed by the columns of `A`, when the columns are
linearly independent and spanning. -/
noncomputable def colsBasis [DecidableEq n] (A : Matrix n n R) (hind : LinearIndependent R A.col)
    (hspan : Submodule.span R (Set.range A.col) = ⊤) : Module.Basis n R (n → R) :=
  Module.Basis.mk hind (ge_of_eq hspan)

/-- The bundled basis `rowsBasis` has the rows of `A` as its vectors: its `i`-th element is
`Row_i A = A.row i`. -/
theorem rowsBasis_apply [DecidableEq n] (A : Matrix n n R) (hind : LinearIndependent R A.row)
    (hspan : Submodule.span R (Set.range A.row) = ⊤) (i : n) :
    rowsBasis A hind hspan i = A.row i := by exact Module.Basis.mk_apply _ _ _

/-- The bundled basis `colsBasis` has the columns of `A` as its vectors: its `j`-th element is
`Col_j A = A.col j`. -/
theorem colsBasis_apply [DecidableEq n] (A : Matrix n n R) (hind : LinearIndependent R A.col)
    (hspan : Submodule.span R (Set.range A.col) = ⊤) (j : n) :
    colsBasis A hind hspan j = A.col j := by exact Module.Basis.mk_apply _ _ _

/-- The bundled row basis of `R^{1×n}` associated with a proof `IsRowBasis A`. -/
noncomputable def IsRowBasis.toBasis [DecidableEq n] {A : Matrix n n R} (h : IsRowBasis A) :
    Module.Basis n R (n → R) :=
  rowsBasis A h.1 h.2

/-- The bundled column basis of `R^{n×1}` associated with a proof `IsColBasis A`. -/
noncomputable def IsColBasis.toBasis [DecidableEq n] {A : Matrix n n R} (h : IsColBasis A) :
    Module.Basis n R (n → R) :=
  colsBasis A h.1 h.2

/-- The `i`-th vector of the bundled row basis `IsRowBasis.toBasis h` is `Row_i A = A.row i`. -/
theorem IsRowBasis.toBasis_apply [DecidableEq n] {A : Matrix n n R} (h : IsRowBasis A) (i : n) :
    h.toBasis i = A.row i := by exact rowsBasis_apply A h.1 h.2 i

/-- The `j`-th vector of the bundled column basis `IsColBasis.toBasis h` is `Col_j A = A.col j`. -/
theorem IsColBasis.toBasis_apply [DecidableEq n] {A : Matrix n n R} (h : IsColBasis A) (j : n) :
    h.toBasis j = A.col j := by exact colsBasis_apply A h.1 h.2 j

/-- Theorem 14.5.2. Let `A ∈ R^{n×n}` over a commutative ring `R`. The following are equivalent:
(i) `A` is invertible, i.e. `IsInvertibleMatrix A`; (ii) the family `{Row_i A}_{i=1}^{n}` is a
basis for `R^{1×n}`; (iii) the family `{Col_j A}_{j=1}^{n}` is a basis for `R^{n×1}`. -/
theorem isInvertibleMatrix_iff_isRowBasis_and_isColBasis {A : Matrix n n R} :
    IsInvertibleMatrix A ↔ IsRowBasis A ∧ IsColBasis A := by
      exact ⟨fun h ↦ ⟨isRowBasis_of_isInvertibleMatrix h, isColBasis_of_isInvertibleMatrix h⟩,
        fun h ↦ isInvertibleMatrix_of_isRowBasis h.1⟩

end

end Ch14

end
