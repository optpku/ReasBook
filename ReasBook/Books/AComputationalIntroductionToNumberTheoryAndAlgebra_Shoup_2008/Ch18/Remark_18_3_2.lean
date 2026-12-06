/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_Coordinates
public import Mathlib.LinearAlgebra.Dual.Basis
public import Mathlib.Data.Matrix.Basic

/-!
# Dual coordinate vectors and `Mat_{𝒮,𝒰}` (Shoup, Remark 18.3.2)

For a basis `𝒮 = (γ₁, …, γ_ℓ)` of `V` over `F`, each projection `π ∈ 𝒟_F(V) = Hom_F(V, F)` has the
coordinate vector `(π(γ₁), …, π(γ_ℓ))ᵀ ∈ F^{ℓ×1}` (owner `dualCoordVec`). With `𝒰 = {1_F}` the
basis of `F` consisting of a single element, this coordinate vector is the matrix
`Mat_{𝒮,𝒰}(π)` of `π` relative to the bases `𝒮` and `𝒰`, and `Mat_{𝒮,𝒰}` is a vector space
isomorphism `𝒟_F(V) → F^{ℓ×1}` (Theorem 14.4.1).

In mathlib the row matrix is the linear equivalence
`LinearMap.toMatrix S (Basis.singleton Unit F) : (V →ₗ[F] F) ≃ₗ[F] Matrix Unit (Fin ℓ) F`;
transposing with `Matrix.transposeLinearEquiv` gives the column matrices `F^{ℓ×1}` and the
source's `Mat_{𝒮,𝒰}`. This file records the entry rule, the identification of `dualCoordVec` with
the column-matrix `Mat_{𝒮,𝒰}(π)`, and the isomorphism clause.
-/

public section

open Module Matrix

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- Remark 18.3.2 (1): the `j`-th component of the coordinate vector of `π ∈ 𝒟_F(V)` relative to
`𝒮` is `π (γ_j)`, i.e. `(π(γ₁), …, π(γ_ℓ))ᵀ` entrywise. -/
theorem dualCoordVec_apply {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (j : Fin ℓ) :
    dualCoordVec S π j = π (S j) :=
  sorry

/-- Remark 18.3.2 (2): with `𝒰 = {1_F}` the basis `Basis.singleton Unit F` of `F`, the
coordinate vector `(π(γ₁), …, π(γ_ℓ))ᵀ` of `π` is the column matrix `Mat_{𝒮,𝒰}(π) ∈ F^{ℓ×1}`,
the transpose of mathlib's row matrix `LinearMap.toMatrix S 𝒰 π`. -/
theorem dualCoordVec_eq_toMatrix {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (j : Fin ℓ) :
    dualCoordVec S π j =
      (LinearMap.toMatrix S (Basis.singleton Unit F) π)ᵀ j () :=
  sorry

/-- Remark 18.3.2 (2), entry form: the column matrix `Mat_{𝒮,𝒰}(π) ∈ F^{ℓ×1}` of `π ∈ 𝒟_F(V)`
relative to `𝒮` and `𝒰 = {1_F}` has `(j, ())`-entry `π (γ_j)`. -/
theorem toMatrix_singleton_apply {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (j : Fin ℓ) :
    (LinearMap.toMatrix S (Basis.singleton Unit F) π)ᵀ j () = π (S j) :=
  sorry

/-- Remark 18.3.2 (3): the map `Mat_{𝒮,𝒰} : 𝒟_F(V) → F^{ℓ×1}` sending `π` to the column vector
`(π(γ₁), …, π(γ_ℓ))ᵀ`, realized as `dualMat S`, is a linear map into the column matrices. -/
noncomputable def dualMat {ℓ : ℕ} (S : Basis (Fin ℓ) F V) :
    (V →ₗ[F] F) →ₗ[F] Matrix (Fin ℓ) Unit F :=
  (Matrix.transposeLinearEquiv Unit (Fin ℓ) F F).toLinearMap.comp
    (LinearMap.toMatrix S (Basis.singleton Unit F)).toLinearMap

/-- Remark 18.3.2 (3), specification: `dualMat S` is `π ↦ Mat_{𝒮,𝒰}(π)`, the transpose of
`LinearMap.toMatrix S 𝒰 π`, and its `j`-th column entry is `π (γ_j)`. -/
theorem dualMat_apply {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) :
    dualMat S π = (LinearMap.toMatrix S (Basis.singleton Unit F) π)ᵀ :=
  sorry

/-- Remark 18.3.2 (3), entry form: the `j`-th entry of the column vector `dualMat S π` is
`π (γ_j)`. -/
theorem dualMat_apply_entry {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (j : Fin ℓ) :
    dualMat S π j () = π (S j) :=
  sorry

/-- Remark 18.3.2 (3): `Mat_{𝒮,𝒰} : 𝒟_F(V) → F^{ℓ×1}` is bijective, hence a vector space
isomorphism (linearity is that of `dualMat S`). -/
theorem dualMat_bijective {ℓ : ℕ} (S : Basis (Fin ℓ) F V) :
    Function.Bijective (dualMat S) :=
  sorry

/-- Remark 18.3.2 (3), function-view form: the coordinate map
`π ↦ (π(γ₁), …, π(γ_ℓ))` from `𝒟_F(V)` to `Fin ℓ → F` is bijective. -/
theorem dualCoordVec_bijective {ℓ : ℕ} (S : Basis (Fin ℓ) F V) :
    Function.Bijective (dualCoordVec S) :=
  sorry

/-- Remark 18.3.2: the canonical dual-coordinate entry rule of mathlib, matching
`dualCoordVec_apply` for the dual basis. -/
example {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) (j : Fin ℓ) :
    (Module.Basis.dualBasis S).equivFun π j = π (S j) :=
  Module.Basis.dualBasis_equivFun S π j

end GeneratingPolynomial

end
