/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Matrix.ColumnRank

/-!
# Definition 14.8.2: the rank of a matrix

The source has established that the row rank and the column rank of a matrix over a field
coincide, and therefore defines the *rank* of a matrix to be their common value.

Mathlib owns the common value as `Matrix.rank A`, the dimension of the range of the column map
`Matrix.mulVecLin A` (`v ↦ A *ᵥ v`). The row side is the dimension of the range of the row map
`Matrix.vecMulLinear A` (`v ↦ v ᵥ* A`). The canonical identifications are

* `Matrix.rank_eq_finrank_span_row` and `Matrix.rank_eq_finrank_span_cols`, expressing the rank as
  the dimension of the row span and of the column span;
* transposition invariance `Matrix.rank Aᵀ = Matrix.rank A` via
  `Matrix.rank_transpose`.

No new rank owner is introduced: the source definition is recorded as the canonical reuse block
below, together with thin bridges identifying the two source computations of the rank.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

open Matrix

-- Definition 14.8.2 (canonical owner): the rank of a matrix is the canonical `Matrix.rank`, and its
-- row/column span characterizations and transposition invariance are already mathlib API.
#check @Matrix.rank
#check @Matrix.rank_eq_finrank_span_row
#check @Matrix.rank_eq_finrank_span_cols
#check @Matrix.rank_transpose

/-- Definition 14.8.2: the row rank of `A` (the dimension of the range of `v ↦ v ᵥ* A`) and the
column rank of `A` (the dimension of the range of `v ↦ A *ᵥ v`) coincide; their common value is
the canonical `Matrix.rank A`. -/
theorem rowRank_eq_columnRank {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (LinearMap.range A.vecMulLinear) =
      Module.finrank F (LinearMap.range A.mulVecLin) := sorry

/-- Companion to the common-value theorem: `Matrix.rank A` is the dimension of the range of the
column map `v ↦ A *ᵥ v`, i.e. of the column space. -/
theorem rank_eq_finrank_range_mulVecLin {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Matrix.rank A = Module.finrank F (LinearMap.range A.mulVecLin) := sorry

end Ch14
