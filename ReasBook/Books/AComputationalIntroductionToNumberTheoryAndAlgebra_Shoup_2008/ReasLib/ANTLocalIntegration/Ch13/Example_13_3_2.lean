/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Example 13.3.2: the canonical quotient map is R-linear. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

def quotientProjection (N : Submodule R M) : M →ₗ[R] M ⧸ N := N.mkQ

theorem quotientProjection_value (N : Submodule R M) (x : M) :
    quotientProjection N x = Submodule.Quotient.mk x := rfl

theorem quotientProjection_linear (N : Submodule R M) (c : R) (x y : M) :
    quotientProjection N (x + y) = quotientProjection N x + quotientProjection N y ∧
    quotientProjection N (c • x) = c • quotientProjection N x := by
  exact ⟨map_add _ x y, map_smul _ c x⟩
end ANTLocal.Ch13
