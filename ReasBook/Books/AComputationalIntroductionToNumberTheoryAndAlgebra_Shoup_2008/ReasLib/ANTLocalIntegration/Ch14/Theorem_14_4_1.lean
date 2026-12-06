/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch14.Definition_14_4_4

/-!
# The matrix map `Mat_{S,T}` is an `R`-module isomorphism (Theorem 14.4)

Shoup, §14.2 "Matrices and linear maps", source text labeled `Theorem 14.4` (the pipeline label for
this item is `Theorem 14.4.1`): let `M` and `N` be `R`-modules with bases `S = {α i}ᵢ` of `M` and
`T = {β j}ⱼ` of `N`. The function `Mat_{S,T} : Hom_R(M, N) ⟶ R^{m×n}` sending an `R`-linear map `ρ`
to its matrix relative to `S` and `T` is an `R`-module isomorphism. In particular, for every matrix
`A ∈ R^{m×n}`, the pre-image of `A` under `Mat_{S,T}` is `Vec_T⁻¹ ∘ λ_A ∘ Vec_S`, where
`λ_A : R^{1×m} ⟶ R^{1×n}` is the linear map corresponding to `A`.

The canonical mathlib owner of `Mat_{S,T}` is the column-convention linear equivalence
`LinearMap.toMatrix v₁ v₂ : (M →ₗ[R] N) ≃ₗ[R] Matrix κ ι R` with inverse `Matrix.toLin v₁ v₂`. The
source's row-convention matrix `Mat_{S,T}(ρ)` is the project owner `LinearMap.toMatrixRow`
(Definition 14.4.4), the transpose of that equivalence's value; `λ_A` is `Matrix.vecMulLinearMap`
(Definition 14.4.1) and the coordinate maps `Vec_S`, `Vec_T` are the linear equivalences
`v₁.equivFun`, `v₂.equivFun`.

This file records the two independent clauses of the source theorem on the row-convention owner
`Mat_{S,T} = LinearMap.toMatrixRow`:

* `Theorem 14.4.1 (1)` — `Mat_{S,T}` is an `R`-module isomorphism, surfaced as bijectivity together
  with the round-trip laws exhibiting `Matrix.toLin` as its inverse.
* `Theorem 14.4.1 (2)` — the pre-image of `A` is `Vec_T⁻¹ ∘ λ_A ∘ Vec_S`, surfaced as an iff and as
  the explicit composite identity in terms of the pre-image owner `LinearMap.toMatrixRowPreimage`.

The column-convention form of the same mathematics is owned by `Ch14/Proposition_14_4_2.lean`; this
item keeps the source-faithful label and the row-convention wording.
-/

public section

open Matrix Module

universe u v

namespace LinearMap

variable {ι κ R : Type u} {M N : Type v}
variable [CommSemiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
variable [Fintype ι] [Finite κ]

/-- The pre-image map `Vec_T⁻¹ ∘ λ_A ∘ Vec_S` of Shoup Theorem 14.4: the `R`-linear map `M →ₗ[R] N`
obtained by taking the coordinate vector `Vec_S` of an element of `M`, multiplying it on the right
by `A` via `λ_A = Matrix.vecMulLinearMap A`, and reading the result back in the basis `T` through
`v₂.equivFun.symm = Vec_T⁻¹`. It is the row-convention owner of the source's pre-image of `A` under
`Mat_{S,T}`. -/
noncomputable def toMatrixRowPreimage (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (A : Matrix ι κ R) : M →ₗ[R] N :=
  (v₂.equivFun.symm : (κ → R) →ₗ[R] N).comp
    ((Matrix.vecMulLinearMap A).comp (v₁.equivFun : M →ₗ[R] ι → R))

/-- Companion value rule for `toMatrixRowPreimage`: on an element `α ∈ M`, the pre-image
`Vec_T⁻¹ ∘ λ_A ∘ Vec_S` evaluates to `Vec_T⁻¹ (Vec_S α * A)`, i.e. the unique element of `N` whose
`T`-coordinate vector is the row-vector product of `Vec_S α` with `A`. -/
theorem toMatrixRowPreimage_apply (v₁ : Basis ι R M) (v₂ : Basis κ R N) (A : Matrix ι κ R)
    (α : M) :
    toMatrixRowPreimage v₁ v₂ A α =
      v₂.equivFun.symm (Matrix.vecMulLinearMap A (v₁.equivFun α)) :=
  by rfl

/-- Theorem 14.4.1 (2), explicit identity form. For every matrix `A : R^{m×n}`, the pre-image of `A`
under `Mat_{S,T}` is exactly the composite `Vec_T⁻¹ ∘ λ_A ∘ Vec_S`, i.e.
`LinearMap.toMatrixRowPreimage v₁ v₂ A`. -/
theorem toMatrixRowPreimage_spec (v₁ : Basis ι R M) (v₂ : Basis κ R N) (A : Matrix ι κ R) :
    toMatrixRowPreimage v₁ v₂ A = v₂.equivFun.symm ∘ₗ Matrix.vecMulLinearMap A ∘ₗ v₁.equivFun :=
  by rfl

variable [DecidableEq ι]

/-- Theorem 14.4.1 (1). The function `Mat_{S,T} : Hom_R(M, N) ⟶ R^{m×n}` sending an `R`-linear map
`ρ` to its matrix relative to bases `S` of `M` and `T` of `N` is an `R`-module isomorphism. It is
surfaced as the bijectivity of the row-convention owner `Mat_{S,T} = LinearMap.toMatrixRow v₁ v₂`,
whose underlying linear equivalence is the canonical `LinearMap.toMatrix v₁ v₂` (the transpose keeps
the two conventions in bijection). -/
theorem toMatrixRow_bijective (v₁ : Basis ι R M) (v₂ : Basis κ R N) :
    Function.Bijective (toMatrixRow v₁ v₂) :=
  by
    change Function.Bijective (fun f ↦ (LinearMap.toMatrix v₁ v₂ f)ᵀ)
    exact (Matrix.transposeLinearEquiv κ ι R R).bijective.comp (LinearMap.toMatrix v₁ v₂).bijective

/-- Theorem 14.4.1 (1), inverse direction. The pre-image of the matrix of `ρ` under `Mat_{S,T}` is
`ρ` itself: sending `ρ` to its matrix and applying the pre-image map `Vec_T⁻¹ ∘ λ_A ∘ Vec_S` with
`A := Mat_{S,T}(ρ)` recovers `ρ`. This is the injectivity half of the `R`-module isomorphism on the
row owner. -/
theorem toMatrixRowPreimage_toMatrixRow (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (f : M →ₗ[R] N) :
    toMatrixRowPreimage v₁ v₂ (toMatrixRow v₁ v₂ f) = f :=
  by
    have h (B : Matrix ι κ R) : toMatrixRowPreimage v₁ v₂ B = Matrix.toLin v₁ v₂ Bᵀ := by
      letI := Fintype.ofFinite κ
      apply LinearMap.ext
      intro x
      rw [toMatrixRowPreimage_apply, Matrix.toLin_apply, ← Basis.equivFun_symm_apply]
      congr 1
      rw [Matrix.vecMulLinearMap_apply, Matrix.mulVec_transpose]
      rfl
    rw [h]
    change Matrix.toLin v₁ v₂ ((LinearMap.toMatrix v₁ v₂ f)ᵀ)ᵀ = f
    rw [Matrix.transpose_transpose, Matrix.toLin_toMatrix]

/-- Theorem 14.4.1 (1), inverse direction on matrices. Every matrix is the matrix of its pre-image
map: `Mat_{S,T}` of `Vec_T⁻¹ ∘ λ_A ∘ Vec_S` is `A`. This is the surjectivity half of the `R`-module
isomorphism on the row owner, produced by the canonical inverse `Matrix.toLin v₁ v₂`. -/
theorem toMatrixRow_toMatrixRowPreimage (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (A : Matrix ι κ R) :
    toMatrixRow v₁ v₂ (toMatrixRowPreimage v₁ v₂ A) = A :=
  by
    have h (B : Matrix ι κ R) : toMatrixRowPreimage v₁ v₂ B = Matrix.toLin v₁ v₂ Bᵀ := by
      letI := Fintype.ofFinite κ
      apply LinearMap.ext
      intro x
      rw [toMatrixRowPreimage_apply, Matrix.toLin_apply, ← Basis.equivFun_symm_apply]
      congr 1
      rw [Matrix.vecMulLinearMap_apply, Matrix.mulVec_transpose]
      rfl
    rw [h]
    change (LinearMap.toMatrix v₁ v₂ (Matrix.toLin v₁ v₂ Aᵀ))ᵀ = A
    rw [LinearMap.toMatrix_toLin, Matrix.transpose_transpose]

/-- Theorem 14.4.1 (2). For every matrix `A : R^{m×n}`, the pre-image of `A` under
`Mat_{S,T} : Hom_R(M, N) ⟶ R^{m×n}` is `Vec_T⁻¹ ∘ λ_A ∘ Vec_S`, the source's pre-image map. Stated
as a characterization: a linear map `ρ` has `Mat_{S,T}(ρ) = A` if and only if `ρ` is that composite,
i.e. `ρ = LinearMap.toMatrixRowPreimage v₁ v₂ A`. -/
theorem toMatrixRow_apply_eq_iff (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N)
    (A : Matrix ι κ R) :
    toMatrixRow v₁ v₂ f = A ↔ f = toMatrixRowPreimage v₁ v₂ A :=
  by
    constructor
    · intro h
      rw [← h, toMatrixRowPreimage_toMatrixRow]
    · intro h
      rw [h, toMatrixRow_toMatrixRowPreimage]

/-- Theorem 14.4.1, row/column bridge. The row-convention owner of this item specializes the
canonical column-convention isomorphism `LinearMap.toMatrix v₁ v₂`: `Mat_{S,T} = toMatrixRow v₁ v₂`
is exactly the transpose of `LinearMap.toMatrix v₁ v₂`. -/
theorem toMatrixRow_eq_transpose_toMatrix (v₁ : Basis ι R M) (v₂ : Basis κ R N)
    (f : M →ₗ[R] N) :
    toMatrixRow v₁ v₂ f = (LinearMap.toMatrix v₁ v₂ f)ᵀ :=
  by rfl

/-- The source's row-coordinate matrix construction is a linear isomorphism. -/
noncomputable def toMatrixRowEquiv (v₁ : Basis ι R M) (v₂ : Basis κ R N) :
    (M →ₗ[R] N) ≃ₗ[R] Matrix ι κ R :=
  (LinearMap.toMatrix v₁ v₂).trans (Matrix.transposeLinearEquiv κ ι R R)

theorem toMatrixRowEquiv_apply (v₁ : Basis ι R M) (v₂ : Basis κ R N) (f : M →ₗ[R] N) :
    toMatrixRowEquiv v₁ v₂ f = toMatrixRow v₁ v₂ f := by rfl

theorem toMatrixRowEquiv_symm_apply (v₁ : Basis ι R M) (v₂ : Basis κ R N) (A : Matrix ι κ R) :
    (toMatrixRowEquiv v₁ v₂).symm A = toMatrixRowPreimage v₁ v₂ A := by
      apply (toMatrixRow_bijective v₁ v₂).1
      rw [← toMatrixRowEquiv_apply, LinearEquiv.apply_symm_apply, toMatrixRow_toMatrixRowPreimage]

end LinearMap

end

-- Canonical reuse: the source's `Mat_{S,T}` is mathlib's `LinearMap.toMatrix` (inverse
-- `Matrix.toLin`), the source's `λ_A` is `Matrix.vecMulLinearMap`, `Vec_S`/`Vec_T` are
-- `Module.Basis.equivFun`, and the standard-basis case is `Matrix.toLin'`.
#check @LinearMap.toMatrix
#check @Matrix.toLin
#check @LinearMap.toMatrix_toLin
#check @Matrix.toLin_toMatrix
#check @LinearMap.toMatrixRow
#check @LinearMap.toMatrixRow_mulVec_repr
#check @Matrix.vecMulLinearMap
#check @Module.Basis.equivFun
