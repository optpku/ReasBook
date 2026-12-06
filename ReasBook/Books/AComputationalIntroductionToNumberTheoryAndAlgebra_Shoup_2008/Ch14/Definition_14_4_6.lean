/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_3_1

/-!
# Uniqueness of the matrix satisfying Shoup eq. (14.2) (Definition 14.4.6)

Shoup, §14.2 "Matrices and linear maps", after eq. (14.2): the matrix `Mat_{S,T}(ρ)` is the only
matrix `A` with `Vec_S α ᵥ* A = Vec_T (ρ α)` for all `α ∈ M`. The source proves this by
subtracting a second solution `A'`, using surjectivity of `Vec_S : M → R^{1×m}` to obtain
`v ᵥ* (A - A') = 0` for every row vector `v`, and then Exercise 14.3.1 to conclude `A - A' = 0`.

The statement is owned by `LinearMap.toMatrixRow_unique` (with the characterization
`LinearMap.toMatrixRow_eq_iff`, the existence law `LinearMap.toMatrixRow_mulVec_repr`, and the
matrix datum `LinearMap.toMatrixRow`) in `Ch14.Definition_14_4_4`, and the injectivity ingredient
used by Exercise 14.3.1 is `Matrix.vecMul_eq_zero_imp_eq_zero` in `Ch14.Exercise_14_3_1`. This
file records the item as a check-only bridge on those owners and declares nothing new.
-/

public section

open Matrix Module

universe u v

/-
Definition 14.4.6

Uniqueness of the matrix `A` in Shoup eq. (14.2): any `A` with `Vec_S α ᵥ* A = Vec_T (ρ α)` for
all `α ∈ M` equals `Mat_{S,T}(ρ)`, and `Mat_{S,T}(ρ)` is characterized as the unique such matrix.
The source's elimination of `A - A'` through surjectivity of `Vec_S` and Exercise 14.3.1 is the
proof of `toMatrixRow_unique`; injectivity of row multiplication is recorded below.
-/
#check (LinearMap.toMatrixRow_unique :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (A : Matrix ι κ R),
    (∀ α : M, v₁.repr α ᵥ* A = v₂.repr (f α)) → A = LinearMap.toMatrixRow v₁ v₂ f)

/-
Definition 14.4.6 (2)

Characterization form of the uniqueness: `A = Mat_{S,T}(ρ)` exactly when `A` satisfies eq. (14.2)
for every `α ∈ M`.
-/
#check (LinearMap.toMatrixRow_eq_iff :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (A : Matrix ι κ R),
    LinearMap.toMatrixRow v₁ v₂ f = A ↔ ∀ α : M, v₁.repr α ᵥ* A = v₂.repr (f α))

/-
Definition 14.4.6 (3)

Existence half: `Mat_{S,T}(ρ)` itself satisfies eq. (14.2) for every `α ∈ M`.
-/
#check (LinearMap.toMatrixRow_mulVec_repr :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ]
    (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) (α : M),
    v₁.repr α ᵥ* LinearMap.toMatrixRow v₁ v₂ f = v₂.repr (f α))

/-
Definition 14.4.6 (4)

The matrix datum `A = Mat_{S,T}(ρ)` whose uniqueness is asserted.
-/
#check (LinearMap.toMatrixRow :
  ∀ {ι κ R : Type u} {M N : Type v} [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] [Fintype ι] [DecidableEq ι] [Finite κ],
    Basis ι R M → Basis κ R N → (M →ₗ[R] N) → Matrix ι κ R)

/-
Definition 14.4.6 (5)

Proof ingredient from Exercise 14.3.1: if every row vector `v` has `v ᵥ* A = 0`, then `A = 0`.
-/
#check (Matrix.vecMul_eq_zero_imp_eq_zero :
  ∀ {m n R : Type u} [Ring R] [Fintype m] (A : Matrix m n R),
    (∀ v : m → R, v ᵥ* A = 0) → A = 0)

end
