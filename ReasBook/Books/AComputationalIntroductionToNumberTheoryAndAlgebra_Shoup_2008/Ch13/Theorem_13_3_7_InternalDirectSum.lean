/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# The internal direct product of two submodules (Theorem 13.11 / 13.3.7)

For a ring `R`, an `R`-module `M`, and submodules `N₁ N₂ ≤ M` with `N₁ ⊓ N₂ = ⊥`, this module
owns the reusable core of Shoup, Theorem 13.11: the additive map

  `ρ : N₁ × N₂ → M,   (α₁, α₂) ↦ α₁ + α₂`

and the resulting `R`-linear isomorphism `N₁ × N₂ ≃ₗ[R] ↥(N₁ ⊔ N₂)` onto the submodule sum
`N₁ + N₂ = N₁ ⊔ N₂`, the source-faithful owner `internalDirectSumEquiv`.

When moreover `N₁ ⊔ N₂ = ⊤` (packaged as `IsCompl N₁ N₂`), the codomain `N₁ ⊔ N₂` is the whole
module, giving the ambient-module companion `internalDirectSumOfDisjoint : (N₁ × N₂) ≃ₗ[R] M`.

Later submodule-sum and coproduct items in Chapter 13 should import this module directly rather
than the source-facing item file.
-/

public section

universe u v w

namespace Submodule

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- The `R`-linear map `ρ : N₁ × N₂ →ₗ[R] M` sending `(α₁, α₂)` to `α₁ + α₂`, built as the sum of
the two submodule inclusions `N₁.subtype`, `N₂.subtype`. It is the map appearing in Shoup,
Theorem 13.11. -/
noncomputable def internalDirectSumMap (N₁ N₂ : Submodule R M) : (N₁ × N₂) →ₗ[R] M :=
  N₁.subtype.coprod N₂.subtype

/-- Value rule for `internalDirectSumMap`: on a pair `(α₁, α₂)` the map is the sum of the two
components, `internalDirectSumMap N₁ N₂ (α₁, α₂) = α₁ + α₂`. This is the source's assignment
`(α₁, α₂) ↦ α₁ + α₂`. -/
theorem internalDirectSumMap_apply (N₁ N₂ : Submodule R M) (x : N₁ × N₂) :
    internalDirectSumMap N₁ N₂ x = (x.1 : M) + (x.2 : M) :=
  LinearMap.coprod_apply N₁.subtype N₂.subtype x

/-- The image of `internalDirectSumMap N₁ N₂` is the submodule sum `N₁ ⊔ N₂`, i.e. the source's
`N₁ + N₂`. -/
theorem range_internalDirectSumMap (N₁ N₂ : Submodule R M) :
    LinearMap.range (internalDirectSumMap N₁ N₂) = N₁ ⊔ N₂ :=
  Eq.symm (sup_eq_range N₁ N₂)

/-- The source-faithful isomorphism of Shoup, Theorem 13.11: for submodules `N₁ N₂ ≤ M` with
`N₁ ⊓ N₂ = ⊥` the summation map `internalDirectSumMap N₁ N₂` restricts to an `R`-linear
isomorphism `N₁ × N₂ ≃ₗ[R] ↥(N₁ ⊔ N₂)` onto the submodule sum `N₁ + N₂ = N₁ ⊔ N₂`. The map is
still `(α₁, α₂) ↦ α₁ + α₂`; injectivity uses `N₁ ⊓ N₂ = ⊥` and surjectivity uses
`range_internalDirectSumMap`. -/
noncomputable def internalDirectSumEquiv (N₁ N₂ : Submodule R M) (h : N₁ ⊓ N₂ = ⊥) :
    (N₁ × N₂) ≃ₗ[R] (N₁ ⊔ N₂ : Submodule R M) :=
  LinearEquiv.ofBijective
    (LinearMap.codRestrict (N₁ ⊔ N₂) (internalDirectSumMap N₁ N₂)
      (fun x => by rw [← range_internalDirectSumMap]; exact LinearMap.mem_range_self _ x))
    ⟨fun x y hxy => by
        have h2 : ((x.1 : M) + (x.2 : M)) = (y.1 : M) + (y.2 : M) := by
          simpa only [LinearMap.codRestrict_apply, internalDirectSumMap_apply] using
            congrArg Subtype.val hxy
        have hd : (x.1 : M) - (y.1 : M) = (y.2 : M) - (x.2 : M) :=
          sub_eq_sub_iff_add_eq_add.mpr (by rw [h2, add_comm])
        have hm1 : (x.1 : M) - (y.1 : M) ∈ N₁ := N₁.sub_mem x.1.property y.1.property
        have hm2 : (x.1 : M) - (y.1 : M) ∈ N₂ := by
          rw [hd]; exact N₂.sub_mem y.2.property x.2.property
        have h0 : (x.1 : M) - (y.1 : M) = 0 := by
          have : (x.1 : M) - (y.1 : M) ∈ N₁ ⊓ N₂ := ⟨hm1, hm2⟩
          rw [h] at this; simpa using this
        have h1 : (x.1 : M) = (y.1 : M) := sub_eq_zero.mp h0
        have h3 : (x.2 : M) = (y.2 : M) := by
          have := h2; rw [h1] at this; exact add_left_cancel this
        exact Prod.ext (Subtype.ext h1) (Subtype.ext h3),
      fun y => by
        have hy : (y : M) ∈ LinearMap.range (internalDirectSumMap N₁ N₂) := by
          rw [range_internalDirectSumMap]; exact y.2
        obtain ⟨x, hx⟩ := LinearMap.mem_range.mp hy
        exact ⟨x, Subtype.ext hx⟩⟩

/-- Value rule for `internalDirectSumEquiv`: on a pair `(α₁, α₂)` the isomorphism is the sum
`α₁ + α₂`, matching the source map `ρ` and `internalDirectSumMap`. -/
theorem internalDirectSumEquiv_apply (N₁ N₂ : Submodule R M) (h : N₁ ⊓ N₂ = ⊥)
    (x : N₁ × N₂) :
    ((internalDirectSumEquiv N₁ N₂ h x : (N₁ ⊔ N₂ : Submodule R M)) : M)
      = (x.1 : M) + (x.2 : M) := by
  change (internalDirectSumMap N₁ N₂) x = (x.1 : M) + (x.2 : M)
  exact internalDirectSumMap_apply N₁ N₂ x

/-- When the submodules `N₁` and `N₂` are complementary (`IsCompl N₁ N₂`, which packages
`N₁ ⊓ N₂ = ⊥` and `N₁ ⊔ N₂ = ⊤`), the summation map `internalDirectSumMap N₁ N₂` is a bijection,
yielding the `R`-linear isomorphism `N₁ × N₂ ≃ₗ[R] M`. This is the isomorphism
`N₁ × N₂ ≅ N₁ + N₂` of Shoup, Theorem 13.11 whenever `N₁ + N₂ = M`. -/
noncomputable def internalDirectSumOfDisjoint (N₁ N₂ : Submodule R M) (h : IsCompl N₁ N₂) :
    (N₁ × N₂) ≃ₗ[R] M :=
  prodEquivOfIsCompl N₁ N₂ h

/-- Value rule for the isomorphism `internalDirectSumOfDisjoint`: on a pair `(α₁, α₂)` the
isomorphism is still the sum `α₁ + α₂`, matching `internalDirectSumMap`. -/
theorem internalDirectSumOfDisjoint_apply (N₁ N₂ : Submodule R M) (h : IsCompl N₁ N₂)
    (x : N₁ × N₂) :
    internalDirectSumOfDisjoint N₁ N₂ h x = (x.1 : M) + (x.2 : M) :=
  coe_prodEquivOfIsCompl' N₁ N₂ h x

end Submodule

end
