/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# The matrix of a linear map relative to two bases (Definition 14.4.7)

Shoup, §14.2 "Matrices and linear maps": with `M`, `N` `R`-modules with bases `S = {α i}ᵢ` and
`T = {β j}ⱼ`, the unique matrix `A` satisfying Shoup eq. (14.2)
`Vec_T (ρ α) = Vec_S α * A` for all `α ∈ M` is called the *matrix of `ρ` relative to `S` and `T`*,
denoted `Mat_{S,T}(ρ)`; it is a function `Hom_R (M, N) → R^{m×n}`.

This naming paragraph introduces no new owner: the matrix, its characterizing equation (14.2) and
its uniqueness are already owned by `Ch14.Definition_14_4_4`'s `LinearMap.toMatrixRow`, together
with the companions `LinearMap.toMatrixRow_mulVec_repr` and `LinearMap.toMatrixRow_unique`. The
complete expected types are fixed by ascriptions below; no declarations are introduced.
-/

public section

open Module Matrix

universe u v

/-
Definition 14.4.7

`Mat_{S,T}(ρ)` is the unique matrix `A` with `Vec_S α ᵥ* A = Vec_T (ρ α)` for every `α : M`; the
labeled clauses are the matrix datum, eq. (14.2) and uniqueness, each owned (and checked here at
full type) by `Ch14.Definition_14_4_4`.
-/
#check (LinearMap.toMatrixRow :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ],
    Basis ι R M → Basis κ R N → (M →ₗ[R] N) → Matrix ι κ R)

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
