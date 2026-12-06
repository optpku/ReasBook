/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace

/-!
# Remark 14.8.1: the column rank and the row rank of a matrix coincide

For an `m × n` matrix `A` over a field `F`, the row space is `rowSpace A =
LinearMap.range A.vecMulLinear` and the column space is the range of `v ↦ A *ᵥ v`
(`LinearMap.range A.mulVecLin`). This remark records that their dimensions agree, so that
row rank and column rank are the same.

The reusable core is `Ch14.rowRank_eq_columnRank` from Definition 14.8.2; the companion below
identifies the common value with the canonical `Matrix.rank A`.
-/

public section

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- Remark 14.8.1: for an `m × n` matrix `A` over a field `F`, the dimension of the row space
(the range of `v ↦ v ᵥ* A`) equals the dimension of the column space (the range of `v ↦ A *ᵥ v`);
that is, the column rank and row rank of `A` are the same. -/
theorem rowRank_eq_columnRank_of_field {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (LinearMap.range A.vecMulLinear) =
      Module.finrank F (LinearMap.range A.mulVecLin) := sorry

/-- Companion to Remark 14.8.1: the common row/column dimension is the canonical matrix rank,
expressed through the row-space dimension `Module.finrank F (LinearMap.range A.vecMulLinear)`. -/
theorem rank_eq_finrank_rowRange {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    Module.finrank F (LinearMap.range A.vecMulLinear) = Matrix.rank A := sorry

end Ch14
