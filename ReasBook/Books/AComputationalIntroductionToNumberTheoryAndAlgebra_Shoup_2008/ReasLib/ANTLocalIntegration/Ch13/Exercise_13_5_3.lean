/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Exercise_13_5_3_Extension
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

universe u v w

/-!
# Exercise 13.5.3: extending values on a linearly independent family to a linear map

Shoup, **Exercise 13.5.3** (prose numbering "Exercise 13.21", section 13.5, "Vector spaces and
dimension"): let `V` and `W` be vector spaces over a field `F`, with `V` finite dimensional, let
`{α_i}_{i=1}^{k}` be a linearly independent family in `V`, and let `β₁, …, β_k` be arbitrary
elements of `W`. Then there is an `F`-linear map `ρ : V → W` with `ρ (α i) = β i` for every `i`.

The explicit construction is `LinearMap.extendOfLinIndependent` (extend `α` to a basis and use
`Basis.constr`), see `Ch13/Exercise_13_5_3_Extension.lean`. Note that finite dimensionality of `V`
is not needed for the construction; it is kept here because the source assumes it.

The construction reuses the canonical mathlib owners `Basis.constr` and `Basis.constr_basis`.
-/

/-- Exercise 13.5.3: if `V` and `W` are vector spaces over a field `F`, `V` is finite dimensional,
`α : Fin k → V` is linearly independent and `β : Fin k → W` are arbitrary, then there is an
`F`-linear map `ρ : V →ₗ[F] W` with `ρ (α i) = β i` for all `i`. -/
theorem exercise_13_5_3_exists_linearMap_extending {F : Type u} {V : Type v} {W : Type w}
    [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    [FiniteDimensional F V] (k : ℕ) (α : Fin k → V) (h : LinearIndependent F α) (β : Fin k → W) :
    ∃ ρ : V →ₗ[F] W, ∀ i, ρ (α i) = β i :=
  sorry
