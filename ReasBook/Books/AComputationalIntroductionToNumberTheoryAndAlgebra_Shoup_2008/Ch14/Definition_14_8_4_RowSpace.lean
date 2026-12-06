/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Row spaces of matrices

For an `m × n` matrix `A` over a field `F`, the *row space* `U ⊆ F^{1×n}` of the source is the span
of the rows of `A`. This module names that subspace as `Ch14.rowSpace` and records its unfolding,
membership, and range-of-row-multiplication API.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The *row space* of a matrix `A : Matrix (Fin m) (Fin n) F`: the subspace of `F^{1×n}` spanned
by the rows of `A`, i.e. `Submodule.span F (Set.range A.row)`. -/
abbrev rowSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  Submodule.span F (Set.range A.row)

/-- Unfolding normal form of the row space: `rowSpace A` is the span of the rows of `A`. -/
theorem rowSpace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    rowSpace A = Submodule.span F (Set.range A.row) :=
  rfl

/-- Membership in the row space: `ū ∈ rowSpace A` exactly when `ū` lies in the span of the rows of
`A`. -/
theorem mem_rowSpace_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (ū : Fin n → F) :
    ū ∈ rowSpace A ↔ ū ∈ Submodule.span F (Set.range A.row) :=
  Iff.rfl

/-- The row space is the range of row multiplication by `A`: `rowSpace A` consists of the vectors
`x ᵥ* A` for `x ∈ F^{1×m}`. -/
theorem rowSpace_eq_range_vecMulLinear {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    rowSpace A = LinearMap.range A.vecMulLinear := sorry

end Ch14

end
