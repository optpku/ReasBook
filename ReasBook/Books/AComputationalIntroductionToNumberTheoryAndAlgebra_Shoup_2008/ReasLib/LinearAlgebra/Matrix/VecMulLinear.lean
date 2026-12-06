/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Composition of the linear maps `v ↦ vA` and `v ↦ vB`

For a semiring `R`, index types `m`, `n`, `p` with `[Fintype m]` and `[Fintype n]`, and matrices
`A : Matrix m n R`, `B : Matrix n p R`, the row-vector linear maps
`Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R` and `Matrix.vecMulLinear B : (n → R) →ₗ[R] p → R`
compose to the linear map of the product:
`Matrix.vecMulLinear (A * B) = (Matrix.vecMulLinear B).comp (Matrix.vecMulLinear A)`.

This is the matrix-multiplication-composition correspondence for row vectors, a consequence of
associativity of matrix multiplication.
-/

public section

namespace Matrix

universe u

variable {m n p : Type u} {R : Type u} [Semiring R] [Fintype m] [Fintype n]

/-- The linear map `v ↦ v ᵥ* (A * B)` is the composite of the linear maps `v ↦ v ᵥ* A` and
`v ↦ v ᵥ* B`, that is,
`Matrix.vecMulLinear (A * B) = (Matrix.vecMulLinear B).comp (Matrix.vecMulLinear A)`. -/
theorem vecMulLinear_mul (A : Matrix m n R) (B : Matrix n p R) :
    vecMulLinear (A * B) = (vecMulLinear B).comp (vecMulLinear A) :=
  sorry

end Matrix

end
