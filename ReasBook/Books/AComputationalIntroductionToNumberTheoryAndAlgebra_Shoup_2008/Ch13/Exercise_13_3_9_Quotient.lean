/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Quotient by a sum with the kernel (Exercise 13.3.9)

For a ring `R`, an `R`-linear map `ρ : M →ₗ[R] M'`, and a submodule `N : Submodule R M`, the module
quotient `M ⧸ (N ⊔ ker ρ)` is `R`-linearly isomorphic to the quotient of the image `ρ(M) = range ρ`
by the image `ρ(N) = Submodule.map ρ N`:

  `M ⧸ (N ⊔ ker ρ) ≃ₗ[R] (range ρ) ⧸ (map ρ N)`.

This is the reusable core of Shoup, Exercise 13.12, and of the submodule correspondence through `ρ`;
later quotient/isomorphism items in Chapter 13 should import this module directly.

The construction descends `ρ` through the quotient map: the map `ρ` is corestricted to
`ρ.toRange : M →ₗ[R] ↥(range ρ)`, and `Submodule.mapQ (N ⊔ ker ρ) (map ρ.toRange N) ρ.toRange h`
factors through `M ⧸ (N ⊔ ker ρ)`, then is upgraded to a `LinearEquiv` by bijectivity. The side
condition `h` is `N ⊔ ker ρ ≤ comap ρ.toRange (map ρ.toRange N)`; the codomain quotient
`↥(range ρ) ⧸ (map ρ.toRange N)` is the source's `ρ(M)/ρ(N)` assembled from `LinearMap.range` and
`Submodule.map`.
-/

public section

universe u v w

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w}
variable [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

/-- The linear map `ρ` corestricted to its image `range ρ`, as a map `M →ₗ[R] ↥(range ρ)`. This is
the owner of the codomain `ρ(M)` in the isomorphism of Exercise 13.3.9. -/
noncomputable def toRange (ρ : M →ₗ[R] M') : M →ₗ[R] ↥(range ρ) :=
  ρ.codRestrict (range ρ) fun x ↦ mem_range_self ρ x

/-- The side condition for the descent `Submodule.mapQ` along `ρ.toRange`: the source submodule
`N ⊔ ker ρ` is contained in the preimage `comap ρ.toRange (map ρ.toRange N)`, because both `N` and
`ker ρ` are, where `ker ρ = ker ρ.toRange` under the corestriction. -/
theorem le_comap_map_sup_ker (ρ : M →ₗ[R] M') (N : Submodule R M) :
    N ⊔ ker ρ ≤ Submodule.comap ρ.toRange (Submodule.map ρ.toRange N) :=
  sorry

/-- The core `R`-linear isomorphism `M ⧸ (N ⊔ ker ρ) ≃ₗ[R] (range ρ) ⧸ (map ρ N)` of
Exercise 13.3.9: the descent of `ρ.toRange` through the quotient map, upgraded to a `LinearEquiv`
by bijectivity. The codomain `↥(range ρ) ⧸ (map ρ.toRange N)` is the source's `ρ(M)/ρ(N)`. -/
noncomputable def quotient_sup_ker_equiv_quotient_map (ρ : M →ₗ[R] M') (N : Submodule R M) :
    (M ⧸ (N ⊔ ker ρ)) ≃ₗ[R] (↥(range ρ) ⧸ (Submodule.map ρ.toRange N)) :=
  LinearEquiv.ofBijective
    (Submodule.mapQ (N ⊔ ker ρ) (Submodule.map ρ.toRange N) ρ.toRange
      (le_comap_map_sup_ker ρ N))
    (sorry)

/-- Computation rule for `quotient_sup_ker_equiv_quotient_map`: on the class of `x : M` it is the
class of `ρ x`, i.e. the source's assignment `x ↦ ρ x` on representatives. -/
theorem quotient_sup_ker_equiv_quotient_map_apply_mk (ρ : M →ₗ[R] M') (N : Submodule R M) (x : M) :
    quotient_sup_ker_equiv_quotient_map ρ N (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (ρ.toRange x) :=
  sorry

/-- Surjectivity companion of `quotient_sup_ker_equiv_quotient_map`: every class in the target
quotient `ρ(M)/ρ(N)` is the image of a class of `M ⧸ (N ⊔ ker ρ)`. -/
theorem quotient_sup_ker_equiv_quotient_map_surjective (ρ : M →ₗ[R] M') (N : Submodule R M) :
    Function.Surjective (quotient_sup_ker_equiv_quotient_map ρ N) :=
  sorry

/-- Injectivity companion of `quotient_sup_ker_equiv_quotient_map`: it is injective on
`M ⧸ (N ⊔ ker ρ)`. -/
theorem quotient_sup_ker_equiv_quotient_map_injective (ρ : M →ₗ[R] M') (N : Submodule R M) :
    Function.Injective (quotient_sup_ker_equiv_quotient_map ρ N) :=
  sorry

end LinearMap

end
