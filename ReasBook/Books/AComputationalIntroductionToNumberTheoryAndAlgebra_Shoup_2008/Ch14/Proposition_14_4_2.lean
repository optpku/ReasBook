/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# The matrix of a linear map: row construction, eq. (14.2) and uniqueness (Proposition 14.4.2)

Proposition 14.4.2 (Shoup, §14.2 "Matrices and linear maps", immediately after Definition 14.4.4).
Conversely to vector/matrix multiplication defining a linear map: let `M` and `N` be `R`-modules
with bases `S = {α i}ᵢ` (`i = 1, …, m`) and `T = {β j}ⱼ` (`j = 1, …, n`), and let
`ρ : M →ₗ[R] N` be an `R`-linear map. Then the matrix `A = Mat_{S,T}(ρ)` whose `i`-th row is the
coordinate vector `Vec_T (ρ (α i))` satisfies

`Vec_S α ᵥ* A = Vec_T (ρ(α))` for every `α ∈ M` (Shoup eq. (14.2)),

and it is the unique matrix with this property. The source's caveat `m, n > 0` is dropped in the
indexed form: neither the equation (14.2) nor the uniqueness sentence depends on the positivity of
`m` or `n`. For `ι` (or `κ`) empty, both sides of eq. (14.2) are the empty
function `Empty → R`, so `toMatrixRow_unique` still identifies `A` uniquely; the checked lemma
therefore carries no unused `Nonempty ι`/`Nonempty κ` hypotheses.

Coordinate vectors are represented by `v₁.repr : M → (ι → R)` and `v₂.repr : N → (κ → R)`, i.e.
`Vec_S = v₁.repr` and `Vec_T = v₂.repr`; right multiplication by a matrix is `ᵥ*` (`vecMul`).
All three clauses are owned by the companions of `LinearMap.toMatrixRow` (Definition 14.4.4),
which is the source's row-convention `Mat_{S,T}`; this item is a labeled canonical reuse, so it
introduces no new declaration.
-/

public section

open Matrix Module

universe u v

variable {ι κ R : Type u} {M N : Type v}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable [Fintype ι] [DecidableEq ι] [Finite κ]

/-
Proposition 14.4.2

The three source clauses, each owned (and checked here at full type) by the companions of
`LinearMap.toMatrixRow` in `Ch14.Definition_14_4_4`: the `i`-th row of `Mat_{S,T}(ρ)` is
`Vec_T (ρ (α i))`, eq. (14.2) holds for every `α : M`, and any matrix satisfying eq. (14.2)
for every `α : M` is `Mat_{S,T}(ρ)`.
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
