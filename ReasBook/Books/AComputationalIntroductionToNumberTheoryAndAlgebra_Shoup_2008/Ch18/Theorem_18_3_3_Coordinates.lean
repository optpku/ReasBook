/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# The matrix/coordinate picture of a sequence `τⁱ(β)` (Shoup, §18.3)

Reusable foundation for the closing observation of Shoup §18.3. Fix a finite-dimensional
`F`-vector space `V` with basis `𝒮 = S`, an `F`-linear map `τ : V →ₗ[F] V`, an element `β ∈ V`,
and the sequence `Ψ = {τⁱ(β)}ᵢ₌₀^∞`. Relative to `𝒮`, elements of `V` are represented by their
coordinate (row) vectors `Vec_𝒮 (·) ∈ F^{1×ℓ}` and elements `π` of the dual space
`𝒟_F(V) = Hom_F(V, F)` by their coordinate (column) vectors `(π(γ₁), …, π(γ_ℓ)) ∈ F^{ℓ×1}`;
the map `τ` has matrix `A = Mat_{S,S}(V, V) ∈ F^{ℓ×ℓ}`, so that applying `τ` corresponds to right
multiplication of the coordinate vector by `A`.

The owners formalized here:

* `matrixOf S τ`, the source's `A = Mat_{S,S}(V,V)`, the row-convention matrix of `τ` relative to
  `𝒮`, namely mathlib's `LinearMap.toMatrix S S τ` (whose `i`-th row is the coordinate vector of
  `τ (S i)`, so that row multiplication by `A` advances the coordinate sequence);
* `coordVec S β`, the coordinate vector `v ∈ F^{1×ℓ}` of `β` (`Basis.repr`);
* `dualCoordVec S π`, the coordinate vector `w ∈ F^{ℓ×1}` of `π ∈ 𝒟_F(V)`, `j ↦ π (S j)`;
* the two coordinate-vector owners `coordVec` and `dualCoordVec` used to state the source's two
  sequence identities; the identities themselves are the labeled source entries in
  `Ch18/Theorem_18_3_3.lean`.

The source text is Shoup, *A Computational Introduction to Number Theory and Algebra*, §18.3; the
labeled source entry is `Ch18/Theorem_18_3_3.lean`.
-/

public section

open Matrix Module

namespace GeneratingPolynomial

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/-- The source's matrix `A = Mat_{S,S}(V, V) ∈ F^{ℓ×ℓ}` of the linear map `τ` relative to the
basis `S`, in the source's row convention: its `i`-th row is the coordinate vector `(S.repr (τ (S i)))`
of `τ (S i)`. This is mathlib's `LinearMap.toMatrix S S τ`, so that right multiplication of the
coordinate vector of `α` by `A` gives the coordinate vector of `τ α`. -/
noncomputable def matrixOf {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (τ : V →ₗ[F] V) :
    Matrix (Fin ℓ) (Fin ℓ) F :=
  LinearMap.toMatrix S S τ

/-- Companion normal-form lemma for `matrixOf`: `A = Mat_{S,S}(V,V)` is mathlib's matrix
`LinearMap.toMatrix S S τ` of `τ`, read in the source's row convention. -/
theorem matrixOf_def {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (τ : V →ₗ[F] V) :
    matrixOf S τ = LinearMap.toMatrix S S τ :=
  sorry

/-- Companion entrywise value rule for `matrixOf`: the `(i, j)`-entry of `A = Mat_{S,S}(V,V)` is
the `j`-th coefficient of `τ (S i)` in the basis `S`, matching the row-convention reading of `A`. -/
theorem matrixOf_apply {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (τ : V →ₗ[F] V) (i j : Fin ℓ) :
    matrixOf S τ i j = S.repr (τ (S i)) j :=
  sorry

/-- Row-vector bridge for `matrixOf`: right multiplication of the row coordinate vector of `α` by
`A = Mat_{S,S}(V,V)` is the coordinate vector of `τ α`, using `LinearMap.toMatrix_mulVec_repr`. -/
theorem matrixOf_mulVec_repr {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (τ : V →ₗ[F] V) (α : V) :
    S.repr α ᵥ* matrixOf S τ = S.repr (τ α) :=
  sorry

/-- The coordinate vector `v ∈ F^{1×ℓ}` of `β ∈ V` relative to the basis `S`, the source's
`Vec_𝒮 (β)`, realized as the function `Basis.repr S β : Fin ℓ → F`. -/
noncomputable def coordVec {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (β : V) : Fin ℓ → F :=
  S.repr β

/-- The coordinate vector `w ∈ F^{ℓ×1}` of the projection `π ∈ 𝒟_F(V) = Hom_F(V, F)` relative to
the basis `S` (and the basis `{1_F}` of `F`), the source's `(π(γ₁), …, π(γ_ℓ))`, realized as
`j ↦ π (S j)`. -/
noncomputable def dualCoordVec {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F) : Fin ℓ → F :=
  fun j => π (S j)

/-- Pairing companion for the dual coordinate vector: evaluating `π` on `α` is the dot product
`dualCoordVec S π ⬝ᵥ coordVec S α` of the two coordinate vectors, which makes the symmetry of the
roles of `β` and `π` in the source's matrix identities manifest. -/
theorem dualCoordVec_dotProduct_coordVec {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (π : V →ₗ[F] F)
    (α : V) :
    dualCoordVec S π ⬝ᵥ coordVec S α = π α :=
  sorry

end GeneratingPolynomial

end
