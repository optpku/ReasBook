/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix of a composite is the product of the matrices (Exercise 14.4.1)

Shoup, §14.2 "Matrices and linear maps", Exercise 14.2: let `σ : M → N` and `τ : N → P` be
`R`-linear maps, and suppose `M`, `N`, `P` have bases `S`, `T`, `U` respectively. Then the
matrix of the composite `τ ∘ σ` relative to `S` and `U` is the product of the matrices:

`Mat_{S,U}(τ ∘ σ) = Mat_{S,T}(σ) · Mat_{T,U}(τ)`.

In this project the source's row-convention matrix `Mat_{S,T}(ρ)` is the owner
`LinearMap.toMatrixRow` (Definition 14.4.4), the transpose of mathlib's column-convention
equivalence `LinearMap.toMatrix`. The composite law is the source-facing theorem
`LinearMap.toMatrixRow_comp` below. Its canonical column-convention counterpart is mathlib's
`LinearMap.toMatrix_comp`, with inverse-direction analogue `Matrix.toLin_mul`; these are recorded
as reuse anchors rather than restated.
-/

public section

open Matrix Module

universe u v

namespace LinearMap

variable {ι κ ρ R : Type u} {M N P : Type v}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
  [Module R M] [Module R N] [Module R P]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Finite ρ]

/-- Exercise 14.4.1. For `R`-linear maps `σ : M →ₗ[R] N` and `τ : N →ₗ[R] P` and bases `v₁` of
`M`, `v₂` of `N`, `v₃` of `P`, the matrix of the composite equals the product of the matrices,
`Mat_{S,U}(τ ∘ σ) = Mat_{S,T}(σ) · Mat_{T,U}(τ)`: in the row-convention owner
`LinearMap.toMatrixRow` this reads
`toMatrixRow v₁ v₃ (τ.comp σ) = toMatrixRow v₁ v₂ σ * toMatrixRow v₂ v₃ τ`. -/
theorem toMatrixRow_comp (v₁ : Basis ι R M) (v₂ : Basis κ R N) (v₃ : Basis ρ R P)
    (σ : M →ₗ[R] N) (τ : N →ₗ[R] P) :
    toMatrixRow v₁ v₃ (τ.comp σ) = toMatrixRow v₁ v₂ σ * toMatrixRow v₂ v₃ τ :=
  sorry

-- Exercise 14.4.1 canonical reuse anchors
-- column-convention composition law (mathlib)
#check @LinearMap.toMatrix_comp
-- entrywise value rule of the column-convention owner
#check @LinearMap.toMatrix_apply
-- inverse-direction bridge: the product matrix is the composite of the associated linear maps
#check @Matrix.toLin_mul
-- transpose anti-multiplicativity carrying the column law to the row convention
#check @Matrix.transpose_mul

end LinearMap

end
