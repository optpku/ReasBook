/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/-!
# Theorem 13.5.15: injectivity and surjectivity coincide for finite dimensional spaces of equal
dimension

Shoup, Theorem 13.27 (recorded here as **Theorem 13.5.15**): if `ρ : V → V'` is an `F`-linear map
and `V`, `V'` are finite dimensional with `dim_F V = dim_F V'`, then `ρ` is injective if and only
if `ρ` is surjective. The field `F` is represented by a `Field K` (the canonical mathlib owner even
allows a `DivisionRing`), the map by a bundled `LinearMap` `ρ : V →ₗ[K] V'`, finite
dimensionality by `FiniteDimensional`, and `dim_F` by `Module.finrank`.

The statement is the canonical mathlib theorem
`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`, so this item is pure canonical reuse.

The kernel/range and linear-equivalence presentations below are companion views of the same
criterion, useful for downstream transformation and construction.
-/

universe u v w

variable {K : Type u} {V : Type v} {V' : Type w}
variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
variable [FiniteDimensional K V] [FiniteDimensional K V']

-- Theorem 13.5.15: `ρ` injective iff `ρ` surjective, under `dim_F V = dim_F V'`.
#check @LinearMap.injective_iff_surjective_of_finrank_eq_finrank
-- Companion: the same criterion expressed as `ker ρ = ⊥` iff `range ρ = ⊤`.
#check @LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
-- Companion construction: an injective map between equal-dimensional spaces
-- is a linear equivalence.
#check @LinearMap.linearEquivOfInjective
