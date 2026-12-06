/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# The coordinate vector of a linear map's value (Proposition 14.4.3)

Proposition 14.4.3 (Shoup, §14.2 "Matrices and linear maps"). Let `M` and `N` be `R`-modules with
bases `S` and `T`, and let `ρ : M →ₗ[R] N` be `R`-linear. For an arbitrary `α ∈ M`, if
`(c₁, …, c_m)` is the coordinate vector `Vec_S α` of `α` relative to `S`, then the coordinate
vector of `ρ α` relative to `T` is the right product of `Vec_S α` with `Mat_{S,T}(ρ)`:

`Vec_T (ρ α) = Vec_S α * Mat_{S,T}(ρ)` (Shoup eq. (14.2)).

Here `Vec_S = v₁.repr`, `Vec_T = v₂.repr`, `Mat_{S,T}(ρ) = LinearMap.toMatrixRow v₁ v₂ ρ`, and
right multiplication by a matrix is `ᵥ*` (`Matrix.vecMul`). The explicit coordinates `cᵢ` are
determined by `v₁.repr α` and are not separate statement data. This item introduces no new
declaration: it is the action law of the existing row-convention owner from Definition 14.4.4.
-/

public section

open Matrix Module

universe u v

variable {ι κ R : Type u} {M N : Type v}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable [Fintype ι] [DecidableEq ι] [Finite κ]

-- Proposition 14.4.3: `Vec_T (ρ α) = Vec_S α * Mat_{S,T}(ρ)` for every `α : M`.
#check @LinearMap.toMatrixRow_mulVec_repr

-- Canonical column-convention law underlying the proposition (mathlib's `LinearMap.toMatrix`).
#check @LinearMap.toMatrix_mulVec_repr

-- Row/column convention bridge between `ᵥ*` and `*ᵥ`.
#check @Matrix.vecMul_transpose

end
