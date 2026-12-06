/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Map

/-!
# Exercise 13.3.10: submodules containing the kernel of a surjective linear map

For a surjective `R`-linear map `ρ : M →ₗ[R] M2`, the submodules of `M` that contain
`ker ρ` correspond, via `N ↦ Submodule.map ρ N`, to all submodules of `M2`, and the
correspondence is an order isomorphism for the inclusion order.
-/

@[expose] public section

variable {R : Type u} {M M2 : Type v} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup M2] [Module R M2]

namespace LinearMap

/-- Exercise 13.3.10: for a surjective `R`-linear map `ρ : M →ₗ[R] M2`, the submodules
of `M` containing `ker ρ` correspond, via `N ↦ Submodule.map ρ N`, to all submodules
of `M2`, and the correspondence preserves the inclusion order. -/
noncomputable def orderIsoSubmodulesOfSurjective (ρ : M →ₗ[R] M2)
    (hρ : Function.Surjective ρ) :
    {N : Submodule R M // LinearMap.ker ρ ≤ N} ≃o Submodule R M2 where
  toFun := fun N ↦ Submodule.map ρ N.1
  invFun := fun P ↦ ⟨Submodule.comap ρ P, sorry⟩
  left_inv := sorry
  right_inv := sorry
  map_rel_iff' := sorry

/-- The order isomorphism of Exercise 13.3.10 sends a submodule containing the kernel
to its image under `ρ`. -/
theorem orderIsoSubmodulesOfSurjective_apply (ρ : M →ₗ[R] M2)
    (hρ : Function.Surjective ρ) (N : {N : Submodule R M // LinearMap.ker ρ ≤ N}) :
    orderIsoSubmodulesOfSurjective ρ hρ N = Submodule.map ρ N.1 :=
  sorry

/-- The inverse of the order isomorphism of Exercise 13.3.10 sends a submodule `P` of
`M2` to its preimage `ρ^{-1}(P)`, which contains `ker ρ`. -/
theorem orderIsoSubmodulesOfSurjective_symm_apply (ρ : M →ₗ[R] M2)
    (hρ : Function.Surjective ρ) (P : Submodule R M2) :
    ((orderIsoSubmodulesOfSurjective ρ hρ).symm P : Submodule R M) =
      Submodule.comap ρ P :=
  sorry

/-- The one-to-one correspondence of Exercise 13.3.10, in unbundled form: for a
surjective `R`-linear map `ρ`, the map `N ↦ Submodule.map ρ N` from submodules of `M`
containing `ker ρ` to submodules of `M2` is bijective. -/
theorem orderIsoSubmodulesOfSurjective_bijective (ρ : M →ₗ[R] M2)
    (hρ : Function.Surjective ρ) :
    Function.Bijective
      (fun N : {N : Submodule R M // LinearMap.ker ρ ≤ N} ↦ Submodule.map ρ N.1) :=
  sorry

end LinearMap
