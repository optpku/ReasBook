/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The linear map corresponding to a matrix (Definition 14.4.1)

Shoup, §14.2 "Matrices and linear maps": for a ring `R`, positive integers `m`, `n` and an
`m × n` matrix `A` over `R`, the map `λ_A : R^{1×m} → R^{1×n}`, `v ↦ vA`, sending a row vector
to its product with `A` on the right, is the R-linear map called the *linear map corresponding
to* `A`.

Row vectors `R^{1×m}` are represented here by the function space `m → R`, and the canonical
mathlib owner of `v ↦ vA` is `Matrix.vecMulLinear A : (m → R) →ₗ[R] n → R`, whose value rule is
`Matrix.vecMulLinear_apply`. The source-facing entry below is a thin bridge onto that owner; the
value rule and the composition law (Shoup eq. (14.1) `λ_B ∘ λ_A = λ_{AB}`) are recorded as
companions.
-/

public section

open Matrix

universe u

namespace Matrix

variable {m n p : Type u} {R : Type u} [CommSemiring R]

/-- Definition 14.4.1. The linear map `λ_A` corresponding to a matrix `A`: the R-linear map
`R^{1×m} → R^{1×n}`, `v ↦ vA`, sending a row vector to its product with `A` on the right,
realized as the canonical mathlib owner `Matrix.vecMulLinear A`. -/
abbrev vecMulLinearMap [Fintype m] (A : Matrix m n R) : (m → R) →ₗ[R] n → R :=
  A.vecMulLinear

/-- Companion value rule for Definition 14.4.1: for a row vector `v`, the linear map `λ_A`
corresponding to `A` evaluates to the product `v ᵥ* A` (the source's `vA`). -/
theorem vecMulLinearMap_apply [Fintype m] (A : Matrix m n R) (v : m → R) :
    vecMulLinearMap A v = v ᵥ* A :=
  rfl

/-- Companion composition law for Definition 14.4.1, mirroring Shoup eq. (14.1): the linear map
corresponding to a product `A * B` is the composite `λ_B ∘ λ_A`, i.e.
`λ_{AB} = λ_B ∘ λ_A`. -/
theorem vecMulLinearMap_mul [Fintype m] [Fintype n]
    (A : Matrix m n R) (B : Matrix n p R) :
    vecMulLinearMap (A * B) = (vecMulLinearMap B).comp (vecMulLinearMap A) :=
  sorry

end Matrix

end

-- Canonical reuse: the source's `λ_A` is mathlib's `Matrix.vecMulLinear`, whose value rule and
-- coercion-level form are already available.
#check @Matrix.vecMulLinear
#check @Matrix.vecMulLinear_apply
#check @Matrix.coe_vecMulLinear
