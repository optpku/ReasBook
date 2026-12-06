/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Exercise_13_3_9_Quotient

open scoped LinearMap

/-!
# Exercise 13.3.9: `M/(N + K) ≅ ρ(M)/ρ(N)`

Shoup, Exercise 13.12 (section 13.3): let `ρ : M →ₗ[R] M'` be an `R`-linear map with kernel
`K = ker ρ`, and let `N ≤ M` be a submodule. Then there is an `R`-module isomorphism

  `M ⧸ (N ⊔ K) ≃ₗ[R] ρ(M) / ρ(N)`,

whose class-level assignment is `x ↦ ρ x`. In the Lean statement `ρ(M)` is `LinearMap.range ρ` and
`ρ(N)` is `Submodule.map ρ N`, so the codomain is the quotient `(range ρ) ⧸ (map ρ.toRange N)`.

The reusable mathematics is owned by the sibling module `Ch13.Exercise_13_3_9_Quotient`, which
defines the corestriction `LinearMap.toRange`, the iso law
`LinearMap.quotient_sup_ker_equiv_quotient_map`, its `_apply_mk` computation rule, and the
injectivity/surjectivity companions. This file keeps the labelled source-facing entry together with
the canonical mathlib owners it reuses.
-/

public section

universe u v w

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- Exercise 13.3.9: for an `R`-linear map `ρ : M →ₗ[R] M'` with kernel `K = ker ρ` and a submodule
`N ≤ M`, there is an `R`-module isomorphism `M ⧸ (N ⊔ K) ≃ₗ[R] ρ(M)/ρ(N)`, where `ρ(M) = range ρ`
and `ρ(N) = Submodule.map ρ N`. This is the source-facing statement, a thin restatement of the
canonical owner `LinearMap.quotient_sup_ker_equiv_quotient_map`. -/
noncomputable def exercise_13_3_9 (ρ : M →ₗ[R] M') (N : Submodule R M) :
    (M ⧸ (N ⊔ ker ρ)) ≃ₗ[R] (range ρ ⧸ (Submodule.map ρ.toRange N : Submodule R (range ρ))) :=
  quotient_sup_ker_equiv_quotient_map ρ N

end LinearMap

end

-- Canonical mathlib owners reused by Exercise 13.3.9 (the descent `Submodule.mapQ` through the
-- quotient map, the range/eval bridges, and the upgrade to a `LinearEquiv`), together with the
-- source-facing bridges owned by `Ch13.Exercise_13_3_9_Quotient`.
#check @Submodule.mapQ
#check @Submodule.mapQ_apply
#check @LinearMap.range_eq_map
#check @Submodule.map_sup
#check @LinearEquiv.ofBijective
-- Source-facing bridges owned by `Ch13.Exercise_13_3_9_Quotient`.
#check @LinearMap.toRange
#check @LinearMap.le_comap_map_sup_ker
#check @LinearMap.quotient_sup_ker_equiv_quotient_map
#check @LinearMap.quotient_sup_ker_equiv_quotient_map_apply_mk
#check @LinearMap.quotient_sup_ker_equiv_quotient_map_surjective
#check @LinearMap.quotient_sup_ker_equiv_quotient_map_injective
#check @LinearMap.exercise_13_3_9
