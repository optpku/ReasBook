/-
Authors: Yankun Wang
-/

module
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Exercise 13.3.8 (book Exercise 13.11). Intersecting with A gives a subquotient
which is isomorphic to a submodule of N1/N2. Denominators are pulled back along
the carrier inclusions. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u v
variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

abbrev upperQuotient (N₁ N₂ : Submodule R M) :=
  (↥N₁) ⧸ Submodule.comap N₁.subtype N₂

abbrev intersectionQuotient (N₁ N₂ A : Submodule R M) :=
  (↥(N₁ ⊓ A)) ⧸ Submodule.comap (N₁ ⊓ A).subtype (N₂ ⊓ A)

theorem intersection_quotient_embeds (N₁ N₂ A : Submodule R M) (h : N₂ ≤ N₁) :
    ∃ P : Submodule R (upperQuotient N₁ N₂),
      Nonempty (intersectionQuotient N₁ N₂ A ≃ₗ[R] P) := by
  sorry
end ANTLocal.Ch13
