/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spanning and independent image families under linear maps

For a ring `R`, `R`-modules `M`, `M'`, a family `v : ι → M` spanning `M`, and an `R`-linear map
`ρ : M →ₗ[R] M'`, the map `ρ` is surjective exactly when the image family
`fun i ↦ ρ (v i)` spans `M'`. Moreover, if that image family is linearly independent, then `ρ`
is injective.

The conclusions are stated for the image family as a function of the index, so they use the
`funext` form of the image set of `v`.
-/

public section

universe u v w x

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w} {ι : Type x}
variable [Ring R] [AddCommGroup M] [Module R M]
variable [AddCommGroup M'] [Module R M']

/-- If the family `v : ι → M` spans `M`, then an `R`-linear map `ρ : M →ₗ[R] M'` is surjective if
and only if the image family `fun i ↦ ρ (v i)` spans `M'`. -/
theorem surjective_iff_span_range_comp (ρ : M →ₗ[R] M') {v : ι → M}
    (hv : Submodule.span R (Set.range v) = ⊤) :
    Function.Surjective ρ ↔ Submodule.span R (Set.range fun i ↦ ρ (v i)) = ⊤ :=
  sorry

/-- If the family `v : ι → M` spans `M` and the image family `fun i ↦ ρ (v i)` under the
`R`-linear map `ρ : M →ₗ[R] M'` is linearly independent, then `ρ` is injective. -/
theorem injective_of_linearIndependent_comp (ρ : M →ₗ[R] M') {v : ι → M}
    (hv : Submodule.span R (Set.range v) = ⊤)
    (hρ : LinearIndependent R fun i ↦ ρ (v i)) :
    Function.Injective ρ :=
  sorry

end LinearMap

end
