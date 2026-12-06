/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_2
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Coordinates of a proper subspace (Exercise 14.4.3)

Shoup, §14.2, Exercise 14.3: let `V` be a vector space over a field `F` with basis
`𝒮 = (αᵢ)`, and let `U ≤ V` be a subspace with `dim U < dim V`. The parity check matrix of `U`
is the matrix of a linear map `V →ₗ[F] (κ → F)` whose kernel is `U`, with `|κ| = dim V - dim U`
columns. The reusable primitive owned here is the coordinate projection of `V` cut down to `U`:
the composite of `Vec_𝒮` with the quotient `U →ₗ[F] (Fin (dim U) → F)` of a basis of `U`. Its
kernel is exactly `U` and its image has full dimension `dim U`, so the split `κ ≅ Fin (dim U) ⊕ Fin
(dim V - dim U)` sends this width-`dim U` projection to a uniform row map whose kernel is `U`.
Later items import this module directly.
-/

public section

open Module

namespace Ch14

universe u v w

variable {ι : Type u} {F : Type u} {V : Type v}
variable [Field F] [AddCommGroup V] [Module F V] [Fintype ι]

/-- `U` is finite-dimensional whenever it sits in a finite-dimensional space `V`; the instance is
inherited from the ambient `StrongRankCondition` and `Module.Finite` facts. -/
instance finiteDimensionalSubspace [FiniteDimensional F V] (U : Submodule F V) :
    FiniteDimensional F U :=
  inferInstance

/-- The quotient projection `U →ₗ[F] (Fin (dim U) → F)` from the subspace to the coordinate space
of a basis of `U`: the concrete column-construction map turning coordinates in `U` into row
vectors of width `dim U`. -/
noncomputable def subspaceQuotient [FiniteDimensional F V] (U : Submodule F V) :
    U →ₗ[F] Fin (finrank F U) → F :=
  (Module.finBasis F U).equivFun.toLinearMap

/-- Companion value rule for `subspaceQuotient`: the quotient projection of `β ∈ U` is its
coordinate vector in the finite basis of `U`. -/
theorem subspaceQuotient_apply [FiniteDimensional F V] (U : Submodule F V) (β : U) :
    subspaceQuotient U β = (Module.finBasis F U).equivFun β :=
  sorry

/-- The quotient projection of `U` is injective: coordinates in a fixed basis of `U` determine the
vector. -/
theorem subspaceQuotient_injective [FiniteDimensional F V] (U : Submodule F V) :
    Function.Injective (subspaceQuotient (F := F) (V := V) U) :=
  sorry

/-- The coordinate projection `V →ₗ[F] (ι → F)`, `α ↦ fun i ↦ Vec_𝒮 α i`: the linear map whose
matrix columns the parity check matrix is built from. -/
noncomputable def coordProj (b : Basis ι F V) : V →ₗ[F] ι → F :=
  (Module.Basis.coordVec b).toLinearMap

/-- Companion value rule for `coordProj`: its value is the coordinate vector `Vec_𝒮 α`. -/
theorem coordProj_apply (b : Basis ι F V) (α : V) : coordProj b α = Module.Basis.coordVec b α :=
  sorry

/-- The coordinate restriction `restrictCoordProj b U : U →ₗ[F] (ι → F)` of the subspace `U`,
`β ↦ fun i ↦ Vec_𝒮 β i`; it is injective since `Vec_𝒮` is invertible. -/
noncomputable def restrictCoordProj (b : Basis ι F V) (U : Submodule F V) : U →ₗ[F] ι → F :=
  (coordProj b).comp U.subtype

/-- Companion value rule for `restrictCoordProj`: on `β ∈ U` it agrees with `Vec_𝒮 β`. -/
theorem restrictCoordProj_apply (b : Basis ι F V) (U : Submodule F V) (β : U) :
    restrictCoordProj b U β = Module.Basis.coordVec b β :=
  sorry

/-- The coordinate restriction of `U` is injective: the coordinates `Vec_𝒮` separate the points
of `U`. -/
theorem restrictCoordProj_injective (b : Basis ι F V) (U : Submodule F V) :
    Function.Injective (restrictCoordProj b U) :=
  sorry

/-- The coordinate restriction of `U` has trivial kernel, so the subspace `U` is exactly the
preimage of the origin under the coordinate projection `Vec_𝒮` restricted to `U`. -/
theorem restrictCoordProj_ker [FiniteDimensional F V] (b : Basis ι F V) (U : Submodule F V) :
    LinearMap.ker (restrictCoordProj b U) = ⊥ :=
  sorry

end Ch14

end
