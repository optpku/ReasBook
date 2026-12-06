/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The column null space of a matrix

This module owns the *column null space* of a matrix `A : Matrix (Fin m) (Fin n) F`, the source's
`{z ∈ F^{n×1} : Az = 0^{m×1}}`: the kernel of the linear map of left-multiplication by `A`,
which
mathlib provides as `Matrix.mulVecLin A : (n → F) →ₗ[F] (m → F)` sending `z ↦ A *ᵥ z`.

It exposes the construction `Ch14.columnNullSpace` together with its membership specification
`mem_columnNullSpace_iff`, so later §14.8 items can import the column-null-space owner without the
full source-facing exercise API.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The *column null space* of a matrix `A : Matrix (Fin m) (Fin n) F`: the set of column vectors
`z ∈ F^{n×1}` with `Az = 0`, realized as the kernel of left-multiplication by `A`, i.e.
`LinearMap.ker A.mulVecLin`. -/
def columnNullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin n → F) :=
  LinearMap.ker A.mulVecLin

/-- Membership specification of the column null space: `z ∈ columnNullSpace A` exactly when
`A *ᵥ z = 0`. -/
theorem mem_columnNullSpace_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (z : Fin n → F) :
    z ∈ columnNullSpace A ↔ A *ᵥ z = 0 :=
  Iff.rfl

end Ch14

end
