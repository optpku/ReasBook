/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The row null space of a matrix

For an `m × n` matrix `A` over a field `F`, the *row null space* is the kernel of the linear map
`λ_A : F^{1×m} → F^{1×n}`, `v ↦ vA`, of Definition 14.4.1. This module owns that subspace
independently of the extended Gaussian elimination data used in §14.5.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F]

/-- The *row null space* of a matrix `A : Matrix (Fin m) (Fin n) F`: the kernel of the row-vector
linear map `λ_A = Matrix.vecMulLinear A`, i.e. the subspace of `F^{1×m}` of vectors `v` with
`v ᵥ* A = 0`. -/
def rowNullSpace {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) : Submodule F (Fin m → F) :=
  LinearMap.ker A.vecMulLinear

/-- Membership specification of the row null space: `v ∈ rowNullSpace A` exactly when the row
vector `v` is annihilated on the right by `A`, i.e. `v ᵥ* A = 0`. -/
theorem mem_rowNullSpace_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (v : Fin m → F) :
    v ∈ rowNullSpace A ↔ v ᵥ* A = 0 := sorry

/-- Membership reformulation as an element of the kernel: a row vector `v` lies in the row null
space of `A` exactly when it lies in the kernel of the row-vector linear map
`λ_A = Matrix.vecMulLinear A`. -/
theorem mem_rowNullSpace_iff_mem_ker {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) (v : Fin m → F) :
    v ∈ rowNullSpace A ↔ v ∈ LinearMap.ker A.vecMulLinear :=
  Iff.rfl

/-- Unfolding normal form of the row null space: `rowNullSpace A` is the kernel of
`λ_A = Matrix.vecMulLinear A`, recorded as an equality of submodules. -/
theorem rowNullSpace_eq_ker_vecMulLinear {m n : ℕ} (A : Matrix (Fin m) (Fin n) F) :
    rowNullSpace A = LinearMap.ker A.vecMulLinear :=
  Submodule.ext fun _ ↦ Iff.rfl

end Ch14

end
