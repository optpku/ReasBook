/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# The image of the linear map of a matrix (Remark 14.4.3)

Shoup, §14.2 "Matrices and linear maps", Remark 14.4.3: for an `m × n` matrix `A`, the image of
the linear map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA` (Definition 14.4.1), is the submodule of
`R^{1×n}` spanned by the rows `Rowᵢ(A)`, `i = 1,…,m`; in particular `λ_A` is surjective exactly
when those rows span `R^{1×n}`.

Row vectors are represented by function spaces `m → R` and `n → R`, `λ_A` by
`Matrix.vecMulLinearMap A`, and the rows by `Matrix.row A`. The span equality and the surjectivity
criterion are owned at the semiring level by mathlib's `range_vecMulLinear`; the
surjectivity form is the companion `Matrix.vecMulLinearMap_surjective_iff` below.
-/

public section

open Matrix

universe u

namespace Matrix

variable {m n : Type u} {R : Type u} [CommSemiring R] [Fintype m]

/-
Remark 14.4.3 (1). The image of the linear map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA`, is the
submodule of `R^{1×n}` spanned by the rows `Rowᵢ(A) = A.row i`, `i = 1,…,m`, i.e.
`LinearMap.range (vecMulLinearMap A) = Submodule.span R (Set.range A.row)`. This is the canonical
mathlib theorem `range_vecMulLinear`, since `vecMulLinearMap A = Matrix.vecMulLinear A`.
-/
#check @_root_.range_vecMulLinear

/-- Remark 14.4.3 (2). The linear map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA`, is surjective if and
only if the rows `Rowᵢ(A) = A.row i`, `i = 1,…,m`, span `R^{1×n}`, i.e.
`Function.Surjective (vecMulLinearMap A) ↔ Submodule.span R (Set.range A.row) = ⊤`. -/
theorem vecMulLinearMap_surjective_iff (A : Matrix m n R) :
    Function.Surjective (vecMulLinearMap A) ↔ Submodule.span R (Set.range A.row) = ⊤ :=
  sorry

end Matrix

end
