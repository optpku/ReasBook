/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_4_3_Restriction
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_1

/-!
# Parity check matrices (Exercise 14.4.3)

Shoup, §14.2 "Matrices and linear maps", Exercise 14.3: let `V` be a vector space over a field
`F` with basis `𝒮 = {α i}ᵢ`, `i ∈ ι` with `|ι| = m`, and let `U ≤ V` be a subspace of
dimension `ℓ < m`. Then there is a matrix `A ∈ F^{m × (m - ℓ)}` whose right multiplication by the
coordinate vector `Vec_𝒮 α` detects membership in `U`:

`α ∈ U  ↔  Vec_𝒮 α · A = 0`  for all `α ∈ V`.

Such an `A` is called a *parity check matrix* for `U`. Here `Vec_𝒮` is `Module.Basis.coordVec`
(Definition 14.4.2) and `Vec_𝒮 α · A` is `Matrix.vecMulLinearMap A (Vec_𝒮 α)` (Definition
14.4.1), the row action `λ_A`.

The matrix is the row-convention matrix of a linear map `V →ₗ[F] (κ → F)` whose kernel is `U`,
with a column type `κ` of cardinality `m - ℓ` (the source's `m - ℓ` columns), specialized to
`Fin (Fintype.card ι - finrank F U)`; the coordinate
primitives for the construction live in `Ch14.Exercise_14_4_3_Restriction`. The concrete
incidence example `U = ker (proj 1)` of `ℚ²` fixes the `2 × 1` case.
-/

public section

open Matrix Module

namespace Ch14

universe u v

variable {ι : Type u} {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
  [FiniteDimensional F V]

/-- Exercise 14.4.3 (EXERCISE 14.3), column-index form. Let `V` be a vector space over a field
`F` with basis `𝒮 = {α i}ᵢ`, `|ι| = m`, and let `U ≤ V` be a subspace of dimension `ℓ < m`. For
any column type `κ` with `|κ| = m - ℓ` there exists a matrix `A ∈ F^{m × (m - ℓ)}` such that for
all `α ∈ V` we have `α ∈ U` if and only if the row vector `Vec_𝒮 α A` is zero, i.e. `Vec_𝒮 α`
lies in the kernel of `λ_A`. Such an `A` is called a parity check matrix for `U`. -/
theorem parityCheckMatrix_exists (b : Basis ι F V) (U : Submodule F V)
    (hU : finrank F U < Fintype.card ι) (κ : Type u) [Fintype κ]
    (hκ : Fintype.card κ = Fintype.card ι - finrank F U) :
    ∃ A : Matrix ι κ F, ∀ α : V,
      α ∈ U ↔ Matrix.vecMulLinearMap A (Module.Basis.coordVec b α) = 0 :=
  sorry

/-- Exercise 14.4.3 (1), canonical column index: the parity check matrix of `U` with column type
`Fin (Fintype.card ι - finrank F U)`, of cardinality `m - ℓ`, giving `α ∈ U ↔ Vec_𝒮 α A = 0` for
all `α ∈ V`. -/
theorem parityCheckMatrix_exists_fin (b : Basis ι F V) (U : Submodule F V)
    (hU : finrank F U < Fintype.card ι) :
    ∃ A : Matrix ι (Fin (Fintype.card ι - finrank F U)) F, ∀ α : V,
      α ∈ U ↔ A.vecMulLinear (Module.Basis.coordVec b α) = 0 :=
  sorry

/-- Exercise 14.4.3 (2). The parity check matrix of `ℚ²` for the line
`U = ker (proj 1) = {α ∣ α 1 = 0}` with respect to the standard basis
`b = Pi.basisFun ℚ (Fin 2)`: the `2 × 1` matrix `!![1; 0]`, whose row multiplication
`Vec_𝒮 α A = α 0` vanishes exactly when `α 1 = 0`. -/
theorem incidenceParityCheckMatrix : ∀ α : Fin 2 → ℚ,
    α ∈ LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ) ↔
      vecMulLinearMap (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) ℚ)
        (Module.Basis.coordVec (Pi.basisFun ℚ (Fin 2)) α) = 0 :=
  sorry

end Ch14

end
