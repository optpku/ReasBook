/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# Constructing the matrix of a linear map (Definition 14.4.3)

Shoup, §14.2 "Matrices and linear maps": let `M` and `N` be `R`-modules with bases
`S = {α i}ᵢ` (indexed by `ι`) and `T = {β j}ⱼ` (indexed by `κ`), and let `ρ : M →ₗ[R] N` be an
`R`-linear map. The aim is a matrix `A ∈ R^{ι × κ}` such that

`v₂.repr (ρ α) = v₁.repr α ᵥ* A` for all `α : M`  (Shoup eq. (14.2)),

i.e. multiplying the coordinate vector `Vec_S α` of `α` on the right by `A` yields `Vec_T (ρ α)`.
Such a matrix is obtained by taking, for every `i : ι`, the `i`-th row `Row_i (A)` to be the
coordinate vector `Vec_T (ρ (α i))`, i.e. `A i = v₂.repr (ρ (v₁ i))`. Equivalently `A` is the
transpose of the column-convention matrix `LinearMap.toMatrix v₁ v₂ ρ`.

This construction is already owned by `LinearMap.toMatrixRow` in `Ch14.Definition_14_4_4`; the
companion lemmas `LinearMap.toMatrixRow_row` and `LinearMap.toMatrixRow_mulVec_repr` record the
row construction and eq. (14.2). This file keeps a thin source-facing bridge and checks both
clauses against their full expected types. The uniqueness clause of the source is owned by
`LinearMap.toMatrixRow_unique` and is not restated here.
-/

public section

open Matrix Module

universe u v

/-
Definition 14.4.3. The construction `A := LinearMap.toMatrixRow v₁ v₂ ρ`, whose rows are
`Row_i (A) = Vec_T (ρ (α i))`, and Shoup eq. (14.2) `Vec_T (ρ α) = Vec_S α ᵥ* A`, both reusing the
canonical owner `LinearMap.toMatrixRow` of `Ch14.Definition_14_4_4`.
-/
#check (LinearMap.toMatrixRow :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ],
    Basis ι R M → Basis κ R N → (M →ₗ[R] N) → Matrix ι κ R)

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

end
