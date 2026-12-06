/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# Constructing the matrix of a linear map from its rows (Definition 14.4.5)

Shoup, §14.2 "Matrices and linear maps", immediately after eq. (14.2): with `M`, `N` `R`-modules
with bases `S = {α i}ᵢ` and `T = {β j}ⱼ`, the matrix `A` of an `R`-linear map `ρ : M →ₗ[R] N`
relative to `S` and `T` is constructed *by its rows*: the `i`-th row `Row_i (A)` is the coordinate
vector `Vec_T (ρ (α i))` of `ρ (α i)` relative to `T`. This matrix then satisfies Shoup eq. (14.2)
`Vec_T (ρ α) = Vec_S α * A` for every `α ∈ M`, and it is the unique matrix with this property
(hence `A = Mat_{S,T}(ρ)`).

The construction introduces no new owner: the matrix `A` and the row law defining it are already
owned by `Ch14.Definition_14_4_4`'s `LinearMap.toMatrixRow`, whose companion lemmas
`LinearMap.toMatrixRow_row`, `LinearMap.toMatrixRow_mulVec_repr` and `LinearMap.toMatrixRow_unique`
record the row construction, eq. (14.2) and the uniqueness clause respectively. This file therefore
does not declare further theorems; it records the source's row construction and its characterization
as a check-only bridge on that owner. Coordinate vectors `R^{1×m}` are the function space `ι → R`,
so `Vec_S` is the coercion of `v₁.repr` and `Vec_T` that of `v₂.repr`.

The complete expected type of each reused declaration is fixed by the following ascriptions.
-/

public section

open Matrix Module

universe u v

/-
Definition 14.4.5

Constructing the matrix `A = Mat_{S,T}(ρ)` by its rows: `Row_i (A) = Vec_T (ρ (α i))`, together
with Shoup eq. (14.2) `Vec_S α ᵥ* A = Vec_T (ρ α)` and the uniqueness of the matrix satisfying it.
Each clause is owned by `Ch14.Definition_14_4_4`, checked here against its full expected type.
-/
#check (LinearMap.toMatrixRow_row :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (i : ι),
    LinearMap.toMatrixRow v₁ v₂ f i = v₂.repr (f (v₁ i)))

#check (LinearMap.toMatrixRow_mulVec_repr :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (α : M),
    v₁.repr α ᵥ* LinearMap.toMatrixRow v₁ v₂ f = v₂.repr (f α))

#check (LinearMap.toMatrixRow_unique :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (A : Matrix ι κ R),
    (∀ α : M, v₁.repr α ᵥ* A = v₂.repr (f α)) → A = LinearMap.toMatrixRow v₁ v₂ f)

end
