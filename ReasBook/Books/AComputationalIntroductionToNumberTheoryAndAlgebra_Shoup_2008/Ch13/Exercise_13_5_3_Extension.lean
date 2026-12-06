/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Extending an independent family to a linear map by prescribed values

Given a linearly independent family `α : ι → V` in a vector space `V` over a field `F` and arbitrary
values `β : ι → W` in a vector space `W`, the data of a linear map `V →ₗ[F] W` taking `α i` to
`β i` is constructed here explicitly: extend `α` to a basis of `V` (indexed by
`ι ⊕ h.sumExtendIndex`) and use `Basis.constr` with the values `β` on the `ι`-summand.

This is the reusable construction underlying Shoup Exercise 13.21 (section 13.5); the labeled
source-facing existence statement lives in `Ch13/Exercise_13_5_3.lean`.
-/

universe u v w x

@[expose] public section

open Module

namespace LinearMap

variable {F : Type u} {V : Type v} {W : Type w} {ι : Type x}
  [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

/-- The `F`-linear map `V →ₗ[F] W` extending `α ↦ β`: `α` is extended to a basis of `V`, and the
values `β` are prescribed on the `α`-indexed basis vectors (all remaining basis vectors map to
`0`). Only the linear independence of `α` is used, not the finite dimensionality of `V`. -/
noncomputable def extendOfLinIndependent (α : ι → V) (h : LinearIndependent F α)
    (β : ι → W) : V →ₗ[F] W :=
  (Module.Basis.sumExtend h).constr F fun j => Sum.elim β (fun _ => 0) j

/-- The map `LinearMap.extendOfLinIndependent α h β` takes `α i` to `β i`. -/
theorem extendOfLinIndependent_apply (α : ι → V) (h : LinearIndependent F α) (β : ι → W)
    (i : ι) : extendOfLinIndependent α h β (α i) = β i :=
  sorry

/-- Uniqueness: if `α` spans `V`, any linear map agreeing with
`LinearMap.extendOfLinIndependent α h β` on the family `α` is equal to it. -/
theorem extendOfLinIndependent_unique (α : ι → V) (h : LinearIndependent F α) (β : ι → W)
    (ρ : V →ₗ[F] W) (hspan : Submodule.span F (Set.range α) = ⊤)
    (hρ : ∀ i, ρ (α i) = β i) : ρ = extendOfLinIndependent α h β :=
  sorry

end LinearMap
