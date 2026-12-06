/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# Exercise 13.3.4: restriction of a linear map and its kernel

Shoup, Exercise 13.7 (section 13.3): let `ρ : M →ₗ[R] M'` be an `R`-linear map, let `N ≤ M` be a
submodule, and let `τ : N →ₗ[R] M'` be the restriction of `ρ` to `N`. Then `τ` is an `R`-linear
map and `Ker τ = Ker ρ ∩ N`.

This file is a source-facing bridge: the two clauses are already owned by mathlib. The restriction
is the bundled owner `LinearMap.domRestrict ρ N : N →ₗ[R] M'`, whose `R`-linearity is its very type,
with the value rule `(ρ.domRestrict N) x = ρ x` (`LinearMap.domRestrict_apply`). The kernel identity
is `LinearMap.ker_domRestrict`, `ker (ρ.domRestrict N) = (ker ρ).comap N.subtype`: the preimage
`(ker ρ).comap N.subtype` is the source's `Ker ρ ∩ N` read inside `N` through the inclusion
`N.subtype`, as witnessed elementwise by `LinearMap.mem_ker`, `Submodule.mem_comap`, and
`Submodule.mem_inf`.
-/

public section

/- Exercise 13.3.4: For an `R`-linear map `ρ : M →ₗ[R] M'` and a submodule `N ≤ M`, the
restriction `τ = ρ.domRestrict N` is an `R`-linear map and `Ker τ = Ker ρ ∩ N`. Both clauses are
the canonical mathlib owners checked below: `LinearMap.domRestrict` (the bundled restriction, with
`LinearMap.domRestrict_apply` as its value rule) realizes `τ : N →ₗ[R] M'`, and
`LinearMap.ker_domRestrict` gives `ker (ρ.domRestrict N) = (ker ρ).comap N.subtype`, the source's
`Ker τ = Ker ρ ∩ N` read inside `N`. -/
#check @LinearMap.domRestrict
#check @LinearMap.domRestrict_apply
#check @LinearMap.ker_domRestrict
#check @LinearMap.mem_ker
#check @Submodule.mem_comap
#check @Submodule.mem_inf

end
