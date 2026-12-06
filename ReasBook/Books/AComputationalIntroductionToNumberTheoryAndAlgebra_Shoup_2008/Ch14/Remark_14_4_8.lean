/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# In words: the coordinate-vector product law (Remark 14.4.8)

Shoup, §14.2 "Matrices and linear maps", after eq. (14.2): if we multiply the coordinate vector of
`α` on the right by `A = Mat_{S,T}(ρ)`, we get the coordinate vector of `ρ(α)`.

This is a prose restatement of eq. (14.2) and introduces no new owner. The row-convention law is
owned by `LinearMap.toMatrixRow_mulVec_repr` in `Ch14.Definition_14_4_4`, and the matrix itself by
`LinearMap.toMatrixRow`. The complete expected types are fixed by ascriptions below; no
declarations are introduced.
-/

public section

open Module Matrix

universe u v

/-
Remark 14.4.8

`Vec_S α ᵥ* Mat_{S,T}(ρ) = Vec_T (ρ α)` for every `α : M`: the source's coordinate vectors are the
basis representations `v₁.repr` and `v₂.repr`, and the matrix is `LinearMap.toMatrixRow v₁ v₂ f`.
-/
#check (LinearMap.toMatrixRow_mulVec_repr :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (α : M),
    v₁.repr α ᵥ* LinearMap.toMatrixRow v₁ v₂ f = v₂.repr (f α))

#check (LinearMap.toMatrixRow :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ],
    Basis ι R M → Basis κ R N → (M →ₗ[R] N) → Matrix ι κ R)

#check (LinearMap.toMatrix_mulVec_repr :
  ∀ {κ ι R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [Finite κ] [DecidableEq ι]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (α : M),
    (LinearMap.toMatrix v₁ v₂ f).mulVec (v₁.repr α) = v₂.repr (f α))

end
