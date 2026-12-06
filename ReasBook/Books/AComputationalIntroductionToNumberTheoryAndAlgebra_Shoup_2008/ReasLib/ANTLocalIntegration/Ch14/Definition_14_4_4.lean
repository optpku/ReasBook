/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The matrix of a linear map relative to two bases (Definition 14.4.4)

Shoup, §14.2 "Matrices and linear maps": let `M` and `N` be `R`-modules with bases
`S = {α i}ᵢ` and `T = {β j}ⱼ`, and let `ρ : M →ₗ[R] N` be an `R`-linear map. The matrix
`Mat_{S,T}(ρ)` is the unique matrix `A` such that, for every `α ∈ M`, the row vector
`Vec_T (ρ α)` is the product of the row vector `Vec_S α` with `A` on the right
(Shoup eq. (14.2)); equivalently, its `i`-th row is the coordinate vector `Vec_T (ρ (α i))`.

Coordinate vectors `R^{1×m}` are represented here by the function space `ι → R`, so `Vec_S` is the
coercion of `v₁.repr` and `Vec_T` is the coercion of `v₂.repr`. The canonical mathlib owner of
`ρ ↦ Vec_T ∘ ρ ∘ (Vec_S)⁻¹` is the column-convention equivalence
`LinearMap.toMatrix v₁ v₂ : (M →ₗ[R] N) ≃ₗ[R] Matrix κ ι R`, with value rule
`LinearMap.toMatrix_apply` (`toMatrix v₁ v₂ f i j = v₂.repr (f (v₁ j)) i`, where `j` indexes the
domain and `i` the codomain) and column-vector rule `LinearMap.toMatrix_mulVec_repr`. The source's
matrix is the transpose of that owner, and it is characterized by the *row-vector* law (14.2). The
source-facing owner below records exactly that row-convention matrix, with value, row, eq. (14.2)
and uniqueness companions.
-/

public section

open Matrix Module

universe u v w

namespace LinearMap

variable {ι κ : Type w} {R : Type u} {M N : Type v}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable [Fintype ι] [Finite κ]
variable [DecidableEq ι]

/-- Definition 14.4.4. The matrix `Mat_{S,T}(ρ)` of an `R`-linear map `ρ : M →ₗ[R] N` relative
to bases `v₁` of `M` and `v₂` of `N`: the `ι × κ` matrix whose `i`-th row is the coordinate vector
of `ρ (v₁ i)` relative to `v₂`. It is the transpose of the canonical column-convention matrix
`LinearMap.toMatrix v₁ v₂ ρ`, and it is the unique matrix satisfying Shoup eq. (14.2)
`Vec_T (ρ α) = Vec_S α * A` for all `α ∈ M`. -/
noncomputable def toMatrixRow (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) :
    Matrix ι κ R :=
  (LinearMap.toMatrix v₁ v₂ f)ᵀ

/-- Companion normal-form lemma for Definition 14.4.4: `Mat_{S,T}(ρ)` is the transpose of the
canonical mathlib matrix `LinearMap.toMatrix v₁ v₂ ρ`, which records the source's row-vector
convention against mathlib's column-vector convention. -/
theorem toMatrixRow_def (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) :
    toMatrixRow v₁ v₂ f = (LinearMap.toMatrix v₁ v₂ f)ᵀ :=
  sorry

/-- Companion entrywise value rule for Definition 14.4.4: the `(i, j)`-entry of `Mat_{S,T}(ρ)` is
the `j`-th coefficient of `ρ (v₁ i)` in the basis `v₂`. -/
theorem toMatrixRow_apply (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N)
    (i : ι)
    (j : κ) : toMatrixRow v₁ v₂ f i j = v₂.repr (f (v₁ i)) j :=
  sorry

/-- Companion row formula for Definition 14.4.4: the `i`-th row of `Mat_{S,T}(ρ)` is the
coordinate vector of `ρ (v₁ i)` relative to `v₂`, i.e. Shoup's `Row_i (A) = Vec_T (ρ (α i))`. -/
theorem toMatrixRow_row (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (f : M →ₗ[R] N) (i : ι) :
    toMatrixRow v₁ v₂ f i = v₂.repr (f (v₁ i)) :=
  sorry

/-- Companion property law for Definition 14.4.4, Shoup eq. (14.2) in the source's row-vector
convention: for every `α ∈ M`, multiplying the coordinate vector `Vec_S α` of `α` on the right by
`Mat_{S,T}(ρ)` yields the coordinate vector `Vec_T (ρ α)` of `ρ α`. -/
theorem toMatrixRow_mulVec_repr (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (f : M →ₗ[R] N) (α : M) :
    v₁.repr α ᵥ* toMatrixRow v₁ v₂ f = v₂.repr (f α) :=
  sorry

/-- Companion uniqueness clause for Definition 14.4.4: `Mat_{S,T}(ρ)` is the only matrix `A` with
`Vec_S α ᵥ* A = Vec_T (ρ α)` for all `α ∈ M`; this makes it the matrix of `ρ` relative to `S`
and `T` as referred to in the later Ch14 items. -/
theorem toMatrixRow_unique (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N)
    (A : Matrix ι κ R) (hA : ∀ α : M, v₁.repr α ᵥ* A = v₂.repr (f α)) :
    A = toMatrixRow v₁ v₂ f :=
  sorry

/-- Companion characterization for Definition 14.4.4: a matrix is `Mat_{S,T}(ρ)` exactly when its
row-vector action sends `Vec_S α` to `Vec_T (ρ α)` for every `α ∈ M`. -/
theorem toMatrixRow_eq_iff (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (f : M →ₗ[R] N) (A : Matrix ι κ R) :
    toMatrixRow v₁ v₂ f = A ↔ ∀ α : M, v₁.repr α ᵥ* A = v₂.repr (f α) :=
  sorry

end LinearMap

end

-- Canonical reuse: the source's `Mat_{S,T}(ρ)` is built from mathlib's column-convention
-- `LinearMap.toMatrix`, its value and `mulVec` rules, and the row/column `ᵥ*`/`*ᵥ` transpose
-- bridges.
#check @LinearMap.toMatrix
#check @LinearMap.toMatrix_apply
#check @Matrix.vecMul_transpose
#check @Matrix.mulVec_transpose
