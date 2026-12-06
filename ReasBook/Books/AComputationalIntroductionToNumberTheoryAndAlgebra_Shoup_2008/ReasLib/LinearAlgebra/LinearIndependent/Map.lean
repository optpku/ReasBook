/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Linear independence under linear maps

For a ring `R` and `R`-modules `M`, `M'`, an injective `R`-linear map `ρ : M →ₗ[R] M'` sends every
linearly independent family `v : ι → M` to the linearly independent family `fun i ↦ ρ (v i)` of
`M'`. The conclusion is stated for the image family as a function of the index, so it is the
`funext` form of the image set of `v`.

This property is the injectivity-hypothesis companion of `LinearIndependent.map'`, whose
hypothesis is triviality of the kernel of the map, and of `LinearIndependent.map`, whose hypothesis
is disjointness of the span of `v` from the kernel.
-/

public section

universe u v w x

namespace LinearIndependent

/-- An injective linear map `ρ : M →ₗ[R] M'` sends a linearly independent family `v : ι → M` to
the linearly independent family `fun i ↦ ρ (v i)` of `M'`. -/
theorem linearIndependent_map_of_injective {R : Type u} {M : Type v} {M' : Type w}
    {ι : Type x} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M'] (ρ : M →ₗ[R] M') (hρ : Function.Injective ρ) {v : ι → M}
    (hv : LinearIndependent R v) : LinearIndependent R fun i ↦ ρ (v i) :=
  sorry

/-- Any linear map `ρ : M →ₗ[R] M'` sends a linearly dependent family `v : ι → M` to the linearly
dependent family of images `fun i ↦ ρ (v i)`. -/
theorem not_linearIndependent_map {R : Type u} {M : Type v} {M' : Type w} {ι : Type x}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (ρ : M →ₗ[R] M') {v : ι → M} (hv : ¬ LinearIndependent R v) :
    ¬ LinearIndependent R fun i ↦ ρ (v i) :=
  sorry

end LinearIndependent

end
