/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Theorem 13.5.16: rank-nullity (dimension formula for a linear map)

Shoup, **Theorem 13.28** (recorded here as Theorem 13.5.16, Chapter 13, §13.5 "Vector spaces and
dimension"): if `V` is a finite dimensional vector space over a field `F` and `ρ : V ⟶ V'` is an
`F`-linear map, then `Im ρ` is a finite dimensional vector space and
`dim_F V = dim_F (Im ρ) + dim_F (Ker ρ)`.

In Lean, `F` is `K` with `[Field K]`, the map is a bundled `ρ : V →ₗ[K] V'`, `Im ρ` is
`LinearMap.range ρ`, `Ker ρ` is `LinearMap.ker ρ`, and `dim_F` is `Module.finrank`. The codomain
`V'` is not assumed finite dimensional, as in the source.

The two independent clauses are recorded as `Theorem 13.5.16 (1)` (finiteness of `Im ρ`) and
`Theorem 13.5.16 (2)` (the dimension equation).

The canonical owner of the equation is `LinearMap.finrank_range_add_finrank_ker`, which states
`dim_F (Im ρ) + dim_F (Ker ρ) = dim_F V` (operands in reverse order); the range-finiteness fact is
the instance `FiniteDimensional.finiteDimensional_range`.
-/

namespace Ch13

@[expose] public section

/-- Theorem 13.5.16 (2): if `V` is finite dimensional over the field `K` and `ρ : V →ₗ[K] V'` is
`K`-linear, then `dim_F V = dim_F (Im ρ) + dim_F (Ker ρ)`. -/
theorem theorem_13_5_16_finrank_add_finrank_ker {K : Type u} {V : Type v} {V' : Type w}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V] (ρ : V →ₗ[K] V') :
    Module.finrank K V
      = Module.finrank K (LinearMap.range ρ) + Module.finrank K (LinearMap.ker ρ) := ρ.finrank_range_add_finrank_ker.symm

/-- Theorem 13.5.16 (1): if `V` is finite dimensional over the field `K` and `ρ : V →ₗ[K] V'` is
`K`-linear, then `Im ρ` is a finite dimensional `K`-vector space.

This fact is also available by typeclass inference via
`FiniteDimensional.finiteDimensional_range`; this declaration records it explicitly. -/
theorem theorem_13_5_16_finiteDimensional_range {K : Type u} {V : Type v} {V' : Type w}
    [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
    [FiniteDimensional K V] (ρ : V →ₗ[K] V') :
    FiniteDimensional K (LinearMap.range ρ) := inferInstance

end

end Ch13
