/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Theorem_18_3_3_Coordinates

/-!
# Coordinate vectors with respect to a fixed basis (Shoup, Definition 18.4.2)

Shoup §18.4 assumes that the elements of the fixed `ℓ`-dimensional `F`-vector space `V` are
represented as coordinate vectors with respect to some fixed basis
`𝒮 = S = (γ₁, …, γ_ℓ)`: a single element `α ∈ V` is represented as a vector of `ℓ` elements
of `F`, namely `Vec_𝒮 (α) = (c₁, …, c_ℓ) ∈ F^ℓ`.

This is a convention rather than a new operation, so the canonical mathlib owner is reused
directly: the linear equivalence `Module.Basis.equivFun S : V ≃ₗ[F] (Fin ℓ → F)`, whose
underlying function is `S.repr` under the finite reindexing `Finsupp.equivFunOnFinite`. The
source spelling `Vec_𝒮 (α)` is the component form `coordVec S α i = S.equivFun α i`, where
`GeneratingPolynomial.coordVec S α = S.repr α` is the §18.3 coordinate vector.
-/

public section

open Module

universe u v

variable {F : Type u} {V : Type v} [Field F] [AddCommGroup V] [Module F V]

/- Definition 18.4.2 (Shoup, §18.4): with respect to a fixed basis
`S : Basis (Fin ℓ) F V`, every element `α : V` is represented by the vector
`S.equivFun α : Fin ℓ → F` of `ℓ` elements of `F`, via the `F`-linear equivalence
`S.equivFun : V ≃ₗ[F] (Fin ℓ → F)`. -/
#check (fun {ℓ : ℕ} (S : Basis (Fin ℓ) F V) =>
  (Module.Basis.equivFun S : V ≃ₗ[F] (Fin ℓ → F)))
#check (fun {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (α : V) =>
  (Module.Basis.equivFun S α : Fin ℓ → F))

/- Definition 18.4.2 (1): the §18.3 component form `GeneratingPolynomial.coordVec S α = S.repr α`
agrees with the `i`-th entry of the coordinate vector `S.equivFun α`, i.e.
`coordVec S α i = S.equivFun α i` for every `i : Fin ℓ`. -/
#check GeneratingPolynomial.coordVec
#check (fun {ℓ : ℕ} (S : Basis (Fin ℓ) F V) (α : V) (i : Fin ℓ) =>
  (GeneratingPolynomial.coordVec S α i = Module.Basis.equivFun S α i : Prop))

end
