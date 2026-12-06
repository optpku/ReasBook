/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Theorem 13.5.10: injectivity and surjectivity for equal finite dimension

Theorem 13.5.10 (Shoup Theorem 13.27): if `ρ : V ⟶ V'` is an `F`-linear map and `V`, `V'` are
finite dimensional `F`-vector spaces with `dim_F V = dim_F V'`, then `ρ` is injective if and only
if `ρ` is surjective.

The field `F` is represented by `K`, the map `ρ` by a bundled `LinearMap V →ₗ[K] V'`, and
`dim_F` by `Module.finrank K`. The statement is exactly the canonical mathlib theorem
`LinearMap.injective_iff_surjective_of_finrank_eq_finrank`, so it is recorded as a labeled
`#check` block rather than redeclared. The project's field-specialized bridge is
`Ch13.proposition_13_5_2_injective_iff_surjective_of_finrank_eq`.
-/

-- Theorem 13.5.10: `ρ` injective ↔ `ρ` surjective when `dim_F V = dim_F V'`.
#check @LinearMap.injective_iff_surjective_of_finrank_eq_finrank

-- Equivalent kernel/range presentation of Theorem 13.5.10.
#check @LinearMap.ker_eq_bot_iff_range_eq_top_of_finrank_eq_finrank
