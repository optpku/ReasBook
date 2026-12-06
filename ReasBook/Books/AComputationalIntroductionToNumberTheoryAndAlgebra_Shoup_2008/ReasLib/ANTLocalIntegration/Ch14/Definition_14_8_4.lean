/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_OrthogonalComplement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_ColumnNullSpace

/-!
# The orthogonal complement of the row space (Definition 14.8.4)

Let `A` be an `m × n` matrix over a field `F`, let `U ⊆ F^{1×n}` be its row space
(`Ch14.rowSpace A`), and let `Uᗮ ⊆ F^{1×n}` be the set of row vectors `ū` whose transpose `ūᵀ`
belongs to the column null space of `A` (`Ch14.columnNullSpace A`). With `r = Matrix.rank A`, the
source states that `Uᗮ` consists precisely of the `ū` orthogonal to every `u ∈ U` in the sense that
`u ⬝ᵥ ū = 0`, that `U` and `Uᗮ` have dimensions `r` and `n - r`, that `(Uᗮ)ᗮ = U`, and that
`U ∩ Uᗮ = {0}` makes `U` and `Uᗮ` complementary.

The orthogonal complement itself is the pre-existing owner `Ch14.orthogonalComplement`; this item
identifies it with the kernel of column multiplication by `A` and records the dimension,
double-complement, and complement consequences for row spaces.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Definition 14.8.4: the orthogonal complement of the row space of `A` is the column null space
of `A`. Equivalently, `ū ∈ (rowSpace A)ᗮ` exactly when `ūᵀ` lies in the column null space of `A`,
i.e. `A *ᵥ ū = 0`; in particular `(rowSpace A)ᗮ` depends only on the row space `U = rowSpace A`
and consists precisely of the row vectors orthogonal to all `u ∈ U` in the sense `u ⬝ᵥ ū = 0`. -/
theorem orthogonalComplement_rowSpace_eq_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    orthogonalComplement (rowSpace A) = LinearMap.ker A.mulVecLin := sorry

/-- Membership form of Definition 14.8.4: `ū ∈ (rowSpace A)ᗮ` exactly when `A *ᵥ ū = 0`. -/
theorem mem_orthogonalComplement_rowSpace_iff {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) F) (ū : Fin n → F) :
    ū ∈ orthogonalComplement (rowSpace A) ↔ A *ᵥ ū = 0 := sorry

/-- Definition 14.8.4: the row space `U` of an `m × n` matrix `A` has dimension `r = Matrix.rank A`
over `F`. -/
theorem finrank_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (rowSpace A) = Matrix.rank A := sorry

/-- Definition 14.8.4: the orthogonal complement `Uᗮ` of the row space of an `m × n` matrix `A` has
dimension `n - r`, where `r = Matrix.rank A`. -/
theorem finrank_orthogonalComplement_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (orthogonalComplement (rowSpace A)) = n - Matrix.rank A := sorry

/-- Definition 14.8.4: the double orthogonal complement of the row space of `A` is the row space
itself, `((rowSpace A)ᗮ)ᗮ = rowSpace A`. -/
theorem doubleOrthogonalComplement_rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    orthogonalComplement (orthogonalComplement (rowSpace A)) = rowSpace A := sorry

/-- Definition 14.8.4: if the row space `U = rowSpace A` meets its orthogonal complement `Uᗮ`
trivially, then `U` and `Uᗮ` are complementary subspaces of `F^{1×n}`. -/
theorem rowSpace_isCompl_orthogonalComplement {m n : ℕ} (A : Matrix (Fin m) (Fin n) F)
    (h : rowSpace A ⊓ orthogonalComplement (rowSpace A) = ⊥) :
    IsCompl (rowSpace A) (orthogonalComplement (rowSpace A)) := sorry

end Ch14

end
