/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Matrix.ColumnRank

/-!
# Remark 14.8.4: the column rank of a matrix

The source defines the *column rank* of an `m × n` matrix `A` over a field `F` to be the dimension
of its column space, where the column space is the subspace of `F^m` spanned by the columns
`{Col_j(A)}_j`, equivalently `{Az : z ∈ F^n}`.

The reusable content lives in `ReasLib/LinearAlgebra/Matrix/ColumnRank.lean`:

* `Matrix.columnSpace A` is the column space `{Az : z}`, the range of `Matrix.mulVecLin A`;
* `Matrix.columnSpace_eq_span_cols` identifies it with the span of the columns `Matrix.col A`;
* `Matrix.rank_eq_finrank_columnSpace` is the source identity `column rank = dim_F (column space)`.
-/

public section

/- Remark 14.8.4: the column rank of `A`, the canonical `Matrix.rank A`, is the dimension over `R`
of its column space `{Az : z}`, the image of `z ↦ A z`. -/
#check (Matrix.rank_eq_finrank_columnSpace :
  ∀ {m : Type} {n : ℕ} {R : Type} [CommSemiring R] (A : Matrix m (Fin n) R),
    A.rank = Module.finrank R (Matrix.columnSpace A))

/- Remark 14.8.4: the column space of `A` is the family of vectors `{Az : z}`. -/
#check (Matrix.columnSpace : ∀ {m : Type} {n : ℕ} {R : Type} [CommSemiring R],
  Matrix m (Fin n) R → Submodule R (m → R))

/- Remark 14.8.4: the column space of `A` is spanned by its columns `{Col_j(A)}_j`. -/
#check (Matrix.columnSpace_eq_span_cols :
  ∀ {m : Type} {n : ℕ} {R : Type} [CommSemiring R] [Fintype m] (A : Matrix m (Fin n) R),
    Matrix.columnSpace A = Submodule.span R (Set.range A.col))

end
