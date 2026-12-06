/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_9_ParityCheck
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_2
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Parity check matrices via the transposed columns (Exercise 14.8.9)

Source numbering: EXERCISE 14.21. In the setting of Exercise 14.3, `V` is a vector space over a
field `F` with basis `𝒮 = b : Basis ι F V` (`|ι| = m`), and `U ≤ V` is a subspace of dimension
`ℓ < m`. A matrix `A ∈ F^{m × (m - ℓ)}` is a parity check matrix for `U` if and only if the
`m - ℓ` translated columns `{Col_j(A)ᵀ}` form a basis of the orthogonal complement of
`Vec_𝒮(U) ⊆ F^{1×m}`.

The right-hand side is formalized in Prop form as `Ch14.IsOrthogonalComplementBasis b U A`: the
family `j ↦ A.transpose j` is a basis of the dot-product orthogonal complement of the coordinate
image `Vec_𝒮(U)` taken inside the row space `Vec_𝒮(V) = Ch14.coordinateImage b ⊤ ⊆ ι → F`,
and that family generates the orthogonal complement: its span `Ch14.transposedColumns A` equals
`Ch14.orthogonalComplementInRowSpace b U`, and that span carries a `κ`-indexed `F`-basis. The two
directions of the characterization are also
exposed piecewise with the labels `Exercise 14.8.9 (1)` and `Exercise 14.8.9 (2)`.
-/

public section

open Matrix Module

universe u uκ v

variable {ι : Type u} {κ : Type uκ} {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [FiniteDimensional F V]
  [Fintype κ]

namespace Ch14

/-- Exercise 14.8.9 (EXERCISE 14.21). In the Exercise 14.3 setting, a matrix
`A : Matrix ι κ F` with `|κ| = m - ℓ` is a parity check matrix for `U` if and only if its
transposed columns `{Col_j(A)ᵀ}` form a basis of the orthogonal complement of `Vec_𝒮(U)` in the
row space `Vec_𝒮(V) ⊆ ι → F`, i.e. they generate that orthogonal complement and are linearly
independent. -/
theorem parityCheck_iff_transposedColumns_orthogonalBasis (b : Basis ι F V)
    (U : Submodule F V) (hU : finrank F U < Fintype.card ι) (A : Matrix ι κ F)
    (hκ : Fintype.card κ = Fintype.card ι - finrank F U) :
    IsParityCheckMatrix b U A ↔ IsOrthogonalComplementBasis b U A :=
  sorry

/-- Exercise 14.8.9 (1). Forward direction: a matrix `A : Matrix ι κ F` with `|κ| = m - ℓ` that
is a parity check matrix for `U` has transposed columns forming a basis of the orthogonal
complement of `Vec_𝒮(U)`. -/
theorem parityCheck_imp_orthogonalComplementBasis (b : Basis ι F V) {U : Submodule F V}
    (hU : finrank F U < Fintype.card ι) {A : Matrix ι κ F}
    (hκ : Fintype.card κ = Fintype.card ι - finrank F U) (hA : IsParityCheckMatrix b U A) :
    IsOrthogonalComplementBasis b U A :=
  sorry

/-- Exercise 14.8.9 (2). Backward direction: if the transposed columns of a matrix
`A : Matrix ι κ F` with `|κ| = m - ℓ` form a basis of the orthogonal complement of `Vec_𝒮(U)`,
then `A` is a parity check matrix for `U`. -/
theorem orthogonalComplementBasis_imp_parityCheck (b : Basis ι F V) {U : Submodule F V}
    (hU : finrank F U < Fintype.card ι) {A : Matrix ι κ F}
    (hκ : Fintype.card κ = Fintype.card ι - finrank F U)
    (hB : IsOrthogonalComplementBasis b U A) : IsParityCheckMatrix b U A :=
  sorry

/-- Exercise 14.8.9 (3). Explicit family form. In the Exercise 14.3 setting, a matrix
`A : Matrix ι κ F` with `|κ| = m - ℓ` is a parity check matrix for `U` if and only if every
transposed column `Col_j(A)ᵀ` lies in the row-space orthogonal complement of `Vec_𝒮(U)` — i.e.
`Vec_𝒮 α ⬝ᵥ Col_j(A)ᵀ = 0` for every `α ∈ U` and every `j : κ` — and, with the same
`|κ| = m - ℓ` column count, those columns are linearly independent and generate the whole
row-space orthogonal complement `Ch14.orthogonalComplementInRowSpace b U`. This is the family form
of `Ch14.parityCheck_iff_transposedColumns_orthogonalBasis`; the generation conjunct is needed
because linear independence alone (e.g. for `κ = ∅`) does not pin the orthogonal complement. -/
theorem transposedColumns_orthogonalBasis_iff (b : Basis ι F V) (U : Submodule F V)
    (hU : finrank F U < Fintype.card ι) (A : Matrix ι κ F)
    (hκ : Fintype.card κ = Fintype.card ι - finrank F U) :
    IsParityCheckMatrix b U A ↔
      (∀ α ∈ U, ∀ j : κ, Module.Basis.coordVec b α ⬝ᵥ A.transpose j = 0) ∧
        transposedColumns A = orthogonalComplementInRowSpace b U ∧
        LinearIndependent F (fun j : κ ↦ A.transpose j) :=
  sorry

end Ch14

end
