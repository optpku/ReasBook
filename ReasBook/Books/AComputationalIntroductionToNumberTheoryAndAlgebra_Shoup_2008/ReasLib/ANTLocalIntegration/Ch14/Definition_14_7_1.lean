/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace

/-!
# Definition 14.7.1: the row space of a matrix

For an `m × n` matrix `A` over a field `F`, the row space is the subspace of `F^{1×n}` spanned by
the rows `Row_i(A)`. Equivalently, it is the image of the row-multiplication map
`λ_A = Matrix.vecMulLinear A`, sending a row vector `v` to `v ᵥ* A`.

The canonical owner is the existing `Ch14.rowSpace`; this item records the two equivalent
descriptions through labeled bridge clauses.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Definition 14.7.1 (1): the row space of `A` is the subspace of `F^{1×n}` spanned by the rows
`Row_i(A)`, i.e. `Submodule.span F (Set.range A.row)`. -/
theorem rowSpace_eq_span_rows {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    rowSpace A = Submodule.span F (Set.range A.row) := sorry

/-- Definition 14.7.1 (2): the row space of `A`, spanned by the rows of `A`, is equivalently the
image of the row-multiplication map `λ_A = Matrix.vecMulLinear A`. -/
theorem rowSpace_eq_range_vecMulLinear_of_span_rows {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) :
    Submodule.span F (Set.range A.row) = LinearMap.range A.vecMulLinear := sorry

end Ch14

end
