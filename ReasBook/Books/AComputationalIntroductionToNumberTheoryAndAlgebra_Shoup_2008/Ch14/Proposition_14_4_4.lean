/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Matrix.Mul
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# Row-centric and column-centric matrices (Proposition 14.4.4)

Proposition 14.4.4 (Shoup, §14.2 "Matrices and linear maps"). The preceding items use a
row-centric point of view: the matrix `A = Mat_{S,T}(ρ)` acts on the coordinate vector `Vec_S α`
of `α ∈ M` by right multiplication of a row vector, and already
`LinearMap.toMatrixRow_mulVec_repr` records Shoup eq. (14.2)
`Vec_S α ᵥ* A = Vec_T (ρ α)`.

By transposing everything one obtains the column-centric point of view: the transposed matrix
`Aᵀ` acts on the column vector `Vec_S α` by left multiplication, again producing the coordinate
vector `Vec_T (ρ α)`:

`Aᵀ *ᵥ Vec_S α = Vec_T (ρ α)`.

This is definitionally the source's transposition, because `LinearMap.toMatrixRow v₁ v₂ f` is
`(LinearMap.toMatrix v₁ v₂ f)ᵀ` (`LinearMap.toMatrixRow_def`), and the column-side law `*ᵥ` on `Aᵀ`
is mathlib's column-convention law `LinearMap.toMatrix_mulVec_repr`. Coordinate vectors are
`Vec_S = v₁.repr : M → (ι → R)` and `Vec_T = v₂.repr : N → (κ → R)`; `*ᵥ` is `Matrix.mulVec` and
`ᵥ*` is `Matrix.vecMul`. No new mathematical object is introduced, so this is a labeled canonical
reuse block.
-/

public section

open Matrix Module

universe u v

variable {ι κ R : Type u} {M N : Type v}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable [Fintype ι] [DecidableEq ι] [Finite κ]

-- Proposition 14.4.4: the column-convention owner `ρ ↦ Vec_T ∘ ρ ∘ (Vec_S)⁻¹`, as the linear
-- equivalence `(M →ₗ[R] N) ≃ₗ[R] Matrix κ ι R` (domain index `ι`, codomain index `κ`).
#check @LinearMap.toMatrix

-- Proposition 14.4.4: column-centric action on the left, `A *ᵥ Vec_S α = Vec_T (ρ α)`.
#check @LinearMap.toMatrix_mulVec_repr

-- Proposition 14.4.4: the transposed action coincides with the source's row matrix
-- `Mat_{S,T}(ρ) = (LinearMap.toMatrix v₁ v₂ ρ)ᵀ`.
#check @LinearMap.toMatrixRow_def

-- Proposition 14.4.4: row-centric action, `Vec_S α ᵥ* Mat_{S,T}(ρ) = Vec_T (ρ α)` (eq. (14.2)).
#check @LinearMap.toMatrixRow_mulVec_repr

-- Proposition 14.4.4: the column map producing `α ↦ A *ᵥ Vec_S α` from a matrix.
#check @Matrix.toLin
#check @Matrix.toLin_apply

-- Proposition 14.4.4: transporting the row law to the column law, `Aᵀ *ᵥ x = x ᵥ* A`.
#check @Matrix.mulVec_transpose
#check @Matrix.vecMul_transpose

-- Proposition 14.4.4: transpose convention for entries/rows of the matrix of a linear map.
#check @LinearMap.toMatrix_apply
#check @LinearMap.toMatrix_transpose_apply

-- Proposition 14.4.4: matrix/map round trip confirming the column action is inverse to
-- `LinearMap.toMatrix`.
#check @LinearMap.toMatrix_toLin
#check @Matrix.toLin_toMatrix

end
