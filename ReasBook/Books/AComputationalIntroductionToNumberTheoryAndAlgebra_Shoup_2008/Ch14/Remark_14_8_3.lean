/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.Matrix.ColumnRank

/-!
# The column space of a matrix (Remark 14.8.3)

The source defines the column space of `A : Matrix m (Fin n) R` as the subspace of `R^m` spanned by
the columns `{Col_j(A)}_{j = 1}^{n}`, equivalently the set `{Az : z ∈ R^n}`.

Both descriptions are owned by `ReasLib/LinearAlgebra/Matrix/ColumnRank.lean`:

* `Matrix.columnSpace A` is the range of `Matrix.mulVecLin A`, i.e. `{A *ᵥ z : z}`;
* `Matrix.columnSpace_eq_span_cols` identifies it with `Submodule.span R (Set.range A.col)`.
-/

public section

/- Remark 14.8.3: the column space of `A` is the set of vectors `{Az : z ∈ R^n}`. -/
#check (Matrix.columnSpace : ∀ {m : Type} {n : ℕ} {R : Type} [CommSemiring R],
  Matrix m (Fin n) R → Submodule R (m → R))

/- Remark 14.8.3: the column space of `A` is the span of its columns `{Col_j(A)}_{j = 1}^{n}`. -/
#check (Matrix.columnSpace_eq_span_cols :
  ∀ {m : Type} {n : ℕ} {R : Type} [CommSemiring R] [Fintype m] (A : Matrix m (Fin n) R),
    Matrix.columnSpace A = Submodule.span R (Set.range A.col))

end
