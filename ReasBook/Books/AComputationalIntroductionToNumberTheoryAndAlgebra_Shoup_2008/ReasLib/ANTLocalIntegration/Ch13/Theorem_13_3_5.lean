/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The first isomorphism theorem for modules (Theorem 13.3.5)

Shoup, Theorem 13.3.5 (section 13.3): let `ρ : M →ₗ[R] M'` be an `R`-linear map with kernel
`K = LinearMap.ker ρ` and image `N' = LinearMap.range ρ`. Then `M ⧸ K ≃ₗ[R] N'`. The class
`[α]_K = Submodule.Quotient.mk α` is sent to `ρ α`, and the resulting map
`ρ̄ : M ⧸ K →ₗ[R] M'` is injective with image `N'`.

The bundled isomorphism is mathlib's `LinearMap.quotKerEquivRange`; the concrete quotient map into
the range submodule is `LinearMap.quotientToRange`, and the specific map into `M'` is the
quotient descent `Submodule.liftQ K ρ le_rfl` along the kernel inclusion.
-/

public section

universe u v w

namespace LinearMap

variable {R : Type u} {M : Type v} {M' : Type w} [Ring R] [AddCommGroup M] [AddCommGroup M']
  [Module R M] [Module R M']

/-- The quotient map `M ⧸ ker ρ →ₗ[R] range ρ` induced by `ρ` through its kernel. -/
noncomputable def quotientToRange (ρ : M →ₗ[R] M') :
    (M ⧸ LinearMap.ker ρ) →ₗ[R] LinearMap.range ρ :=
  ρ.quotKerEquivRange.toLinearMap

/-- The map `quotientToRange ρ` agrees with the specific map `ρ̄ : M ⧸ ker ρ →ₗ[R] M'` of
`Submodule.liftQ (ker ρ) ρ le_rfl` on the class `[α]_K` of `α`, and that map sends `[α]_K` to
`ρ α`. -/
theorem quotientToRange_apply_mk (ρ : M →ₗ[R] M') (α : M) :
    (((Submodule.liftQ (LinearMap.ker ρ) ρ le_rfl) (Submodule.Quotient.mk α) : M')) = ρ α := sorry

end LinearMap

/-! Canonical mathlib owners behind Theorem 13.3.5: the bundled isomorphism, its value rule, and
the injectivity and image facts for the quotient descent into `M'`.

Theorem 13.3.5. Let `ρ : M →ₗ[R] M'` be an `R`-linear map with kernel `K = LinearMap.ker ρ`
and image `N' = LinearMap.range ρ`. Then there is an `R`-module isomorphism
`M ⧸ K ≃ₗ[R] N'`; specifically, the map `ρ̄ : M ⧸ K →ₗ[R] M'` induced by `ρ` sends the class
`[α]_K` to `ρ α` and is an injective `R`-linear map with image `N'`. -/

#check @LinearMap.quotKerEquivRange
#check @LinearMap.quotKerEquivRange_apply_mk
#check @Submodule.ker_liftQ_eq_bot
#check @Submodule.range_liftQ

end
