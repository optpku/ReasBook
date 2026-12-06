/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_8_1_ColumnNullSpace

/-!
# The column null space of a matrix (Definition 14.8.3)

For an `m × n` matrix `A` over a field `F`, the source defines the *column null space* of `A`
as the kernel of the linear map given by multiplication on the left by `A`, i.e. the set of column
vectors `z ∈ F^{n×1}` with `Az = 0_{F}^{m×1}` (Definition 14.8.3).

The owner `Ch14.columnNullSpace` and the membership specification
`Ch14.mem_columnNullSpace_iff` already live in
`Ch14/Exercise_14_8_1_ColumnNullSpace.lean`; this file checks that owner against the source's
definition and records no further declaration.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/- Definition 14.8.3: for an `m × n` matrix `A` over a field `F`, the column null space of `A` is
the kernel of the linear map `Matrix.mulVecLin A` given by multiplication on the left by `A`,
so that `z ∈ columnNullSpace A` exactly when `Az = 0`. -/
#check (columnNullSpace :
  ∀ {F : Type} [Field F] {m n : ℕ}, Matrix (Fin m) (Fin n) F → Submodule F (Fin n → F))

end Ch14

end
