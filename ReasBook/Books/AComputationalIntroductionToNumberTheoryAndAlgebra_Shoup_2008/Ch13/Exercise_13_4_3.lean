/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.LinearAlgebra.LinearIndependent.Map

/-!
# Exercise 13.4.3: an injective linear map preserves linear independence

Shoup, **Exercise 13.4.3** (Shoup, Exercise 13.16, Chapter 13, §13.4 "Linear independence and
bases"): let `ρ : M ⟶ M'` be an injective `R`-linear map and let `{α_i}_{i = 1}^n` be a linearly
independent family of elements of an `R`-module `M`. Then `{ρ(α_i)}_{i = 1}^n` is a linearly
independent family of elements of `M'`.

In Lean the source family `{α_i}_{i = 1}^n` is `v : ι → M` over an index type `ι`, its image is
`fun i ↦ ρ (v i)`, and the source's "`ρ` is injective" is `Function.Injective ρ`. The source's
finite index set `{1, …, n}` is expressed through a general index type `ι`, which is the canonical
mathlib level. The reusable statement lives in the canonical owner
`ReasLib.LinearAlgebra.LinearIndependent.Map`, as `LinearIndependent.linearIndependent_map_of_injective`.
-/

/- Exercise 13.4.3: an injective R-linear map ρ : M →ₗ[R] M' sends a linearly independent family
`{α_i}` of `M` to the linearly independent family `{ρ(α_i)}` of `M'. -/
#check (LinearIndependent.linearIndependent_map_of_injective :
  ∀ {R : Type _} {M : Type _} {M' : Type _} {ι : Type _} [Ring R] [AddCommGroup M]
    [Module R M] [AddCommGroup M'] [Module R M'], (ρ : M →ₗ[R] M') → Function.Injective ρ →
    ∀ {v : ι → M}, LinearIndependent R v → LinearIndependent R fun i ↦ ρ (v i))

/-!
Canonical owners consumed by this item:

* `LinearIndependent.map'` — the injective-linear-map owner: an injective `R`-linear map `f` sends a
  linearly independent family `v` to the linearly independent family `f ∘ v`, assuming
  `LinearMap.ker f = ⊥`; the source theorem is this owner with `v` the source family and `ρ` the
  injective map.
* `LinearMap.ker_eq_bot` — the bridge identifying `LinearMap.ker ρ = ⊥` with injectivity of `ρ`,
  the exact form of the source's hypothesis.
* `LinearIndependent.map` — the more general owner whose hypothesis is disjointness of
  `Submodule.span R (Set.range v)` and `LinearMap.ker ρ`.
-/

#check @LinearIndependent.map'
#check @LinearMap.ker_eq_bot
#check @LinearIndependent.map
