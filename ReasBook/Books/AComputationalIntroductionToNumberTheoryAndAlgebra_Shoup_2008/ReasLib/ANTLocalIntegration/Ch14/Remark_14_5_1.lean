/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import Mathlib.LinearAlgebra.Matrix.Invertible

/-!
# Transpose and invertibility (Remark 14.5.1)

Shoup, §14.3 "The inverse of a matrix", Remark 14.5.1: a square matrix `A : R^{n×n}` is
invertible if and only if its transpose `Aᵀ` is invertible, and in that case
`(Aᵀ)⁻¹ = (A⁻¹)ᵀ`. The source justification is that `B * A = 1 = A * B` holds exactly when
`Bᵀ * Aᵀ = 1 = Aᵀ * Bᵀ`, using `(M * N)ᵀ = Nᵀ * Mᵀ`.

The source vocabulary is `Ch14.IsInvertibleMatrix` and `Ch14.IsMatrixInverse` (Definition
14.5.1), with `⅟A` the chosen inverse. The canonical data-level results are mathlib's
`Matrix.invertibleTranspose`, `Matrix.invertibleOfInvertibleTranspose`,
`Matrix.transposeInvertibleEquivInvertible` and `Matrix.transpose_invOf`; the declarations
below are thin source-facing bridges to them. The chosen inverse `⅟A` is not the total
determinant–adjugate inverse `Matrix.inv`.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]

/-- The raw equation step behind Remark 14.5.1: if `B` is an inverse of `A`
(`B * A = 1 = A * B`), then `Bᵀ` is an inverse of `Aᵀ` because transposition reverses products
and fixes the identity, `(M * N)ᵀ = Nᵀ * Mᵀ` and `1ᵀ = 1`. -/
theorem isMatrixInverse_transpose {B A : Matrix n n R} (h : IsMatrixInverse B A) :
    IsMatrixInverse Bᵀ Aᵀ := sorry

/-- The converse of the raw equation step: if `Bᵀ` is an inverse of `Aᵀ`, then `B` is an
inverse of `A`. -/
theorem isMatrixInverse_of_transpose {B A : Matrix n n R} (h : IsMatrixInverse Bᵀ Aᵀ) :
    IsMatrixInverse B A := sorry

/-- Remark 14.5.1 (1). A square matrix `A` is invertible if and only if the transposed matrix
`Aᵀ` is invertible. -/
theorem isInvertibleMatrix_transpose_iff (A : Matrix n n R) :
    IsInvertibleMatrix A ↔ IsInvertibleMatrix Aᵀ := sorry

/-- Remark 14.5.1 (1). The forward direction, for use as a hypothesis builder: an invertible matrix
has an invertible transpose. -/
theorem isInvertibleMatrix_transpose_of {A : Matrix n n R} (h : IsInvertibleMatrix A) :
    IsInvertibleMatrix Aᵀ := sorry

/-- Remark 14.5.1 (1). The backward direction, for use as a hypothesis builder: a matrix with
invertible transpose is invertible. -/
theorem isInvertibleMatrix_of_transpose {A : Matrix n n R} (h : IsInvertibleMatrix Aᵀ) :
    IsInvertibleMatrix A := sorry

/-- Remark 14.5.1 (2). If `A` has chosen inverse `⅟A`, then `(⅟A)ᵀ` is an inverse of `Aᵀ` in
the sense of `IsMatrixInverse`, i.e. `(Aᵀ)⁻¹ = (A⁻¹)ᵀ`. -/
theorem transpose_invOf_isMatrixInverse (A : Matrix n n R) [Invertible A] :
    IsMatrixInverse (⅟A)ᵀ Aᵀ := sorry

/-- Remark 14.5.1 (2). The chosen inverse of `Aᵀ` is the transpose of the chosen inverse of `A`:
`⅟(Aᵀ) = (⅟A)ᵀ`, the data-level form of `(Aᵀ)⁻¹ = (A⁻¹)ᵀ`. -/
theorem invOf_transpose_eq_transpose_invOf (A : Matrix n n R) [Invertible A] [Invertible Aᵀ] :
    ⅟(Aᵀ) = (⅟A)ᵀ := sorry

end Ch14
