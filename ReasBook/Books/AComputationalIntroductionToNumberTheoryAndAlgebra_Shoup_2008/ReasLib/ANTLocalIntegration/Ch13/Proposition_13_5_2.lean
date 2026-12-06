/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Fintype.Card

public section

/-!
# Proposition 13.5.2: injectivity and surjectivity coincide for finite dimensional spaces of equal
dimension

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 393.





The mathematical content announced here is Shoup Theorem 13.27: for a linear map `ρ : V → V'`
between finite dimensional `F`-vector spaces with `dim_F V = dim_F V'`, `ρ` is injective if and only
if it is surjective. The fixed field `F` is represented by a `Field K` (the canonical mathlib owner
even allows a `DivisionRing`), the map by a bundled `LinearMap`, and the dimension by
`Module.finrank`.
-/

universe u v w

variable {K : Type u} {V : Type v} {V' : Type w}
variable [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- Proposition 13.5.2 (Shoup Theorem 13.27): for `F`-linear maps `ρ : V → V'` between finite
dimensional `F`-vector spaces with `dim_F V = dim_F V'`, injectivity and surjectivity are
equivalent: `Function.Injective ρ ↔ Function.Surjective ρ`. Finite dimensionality plays the role of
finite cardinality. This is the canonical mathlib theorem
`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`, specialized to a field. -/
theorem proposition_13_5_2_injective_iff_surjective_of_finrank_eq
    [FiniteDimensional K V] [FiniteDimensional K V'] (h : Module.finrank K V = Module.finrank K V')
    (ρ : V →ₗ[K] V') : Function.Injective ρ ↔ Function.Surjective ρ :=
  ρ.injective_iff_surjective_of_finrank_eq_finrank h

-- Canonical mathlib owners of the linear-map statement and of the finite-set observation in the
-- source prose (finite sets of equal size). The kernel/range form records the same criterion.
#check @LinearMap.injective_iff_surjective_of_finrank_eq_finrank
#check @LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
#check @Finite.injective_iff_surjective_of_equiv
