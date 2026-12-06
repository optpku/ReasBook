/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch13.Theorem_13_3_7_InternalDirectSum
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Projection

/-!
# Theorem 13.3.7: the internal direct product `N₁ × N₂ ≅ N₁ + N₂`

Shoup, Theorem 13.11 (section 13.3, labelled as Theorem 13.3.7 in the item numbering): let `M` be
an `R`-module with submodules `N₁`, `N₂` such that `N₁ ∩ N₂ = {0_M}`. Then there is an
`R`-module isomorphism

  `N₁ × N₂ ≅ N₁ + N₂`

given by the map `ρ : N₁ × N₂ → N₁ + N₂`,
`(α₁, α₂) ↦ α₁ + α₂`.

In Lean the source's `{0_M}` condition is `N₁ ⊓ N₂ = ⊥`, and the source's `N₁ + N₂` is the
submodule sum `N₁ ⊔ N₂`. The reusable mathematics lives in the sibling module
`Ch13.Theorem_13_3_7_InternalDirectSum`: the summation map `ρ` is the bundled `R`-linear map
`Submodule.internalDirectSumMap`, whose range is `N₁ ⊔ N₂`
(`Submodule.range_internalDirectSumMap`). The faithful isomorphism `N₁ × N₂ ≃ₗ[R] ↥(N₁ ⊔ N₂)`
under the single hypothesis `N₁ ⊓ N₂ = ⊥` is `Submodule.internalDirectSumEquiv`; the source-facing
entry below is stated directly in terms of it. The convention `N₁ + N₂ = M`, i.e. the target being
the ambient module `M`, is the packaged hypothesis `IsCompl N₁ N₂` and is recorded as the
companion `Submodule.internalDirectSumOfDisjoint : (N₁ × N₂) ≃ₗ[R] M`.
-/

public section

universe u v w

/-- Theorem 13.3.7: let `M` be an `R`-module with submodules `N₁`, `N₂` such that
`N₁ ∩ N₂ = {0_M}` (`N₁ ⊓ N₂ = ⊥`). Then there is an `R`-module isomorphism
`N₁ × N₂ ≅ N₁ + N₂`, i.e. `(N₁ × N₂) ≃ₗ[R] ↥(N₁ ⊔ N₂)`, given by the map `ρ`,
`(α₁, α₂) ↦ α₁ + α₂`. This is the source-faithful statement, whose bundled isomorphism is
`Submodule.internalDirectSumEquiv` with value rule `Submodule.internalDirectSumEquiv_apply`. -/
noncomputable def internalDirectSumEquivOfDisjoint {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M]
    (N₁ N₂ : Submodule R M) (h : N₁ ⊓ N₂ = ⊥) : (N₁ × N₂) ≃ₗ[R] (N₁ ⊔ N₂ : Submodule R M) :=
  Submodule.internalDirectSumEquiv N₁ N₂ h

end

-- Canonical mathlib owners reused by Theorem 13.3.7: the binary coproduct of linear maps and its
-- value rule, the submodule product/sum identification, and the bundled isomorphism
-- `N₁ × N₂ ≃ₗ[R] M` for complementary submodules (the ambient-module convention).
#check @LinearMap.coprod
#check @LinearMap.coprod_apply
#check @Submodule.sup_eq_range
#check @Submodule.prodEquivOfIsCompl
#check @Submodule.coe_prodEquivOfIsCompl'
-- Source-facing bridges owned by `Ch13.Theorem_13_3_7_InternalDirectSum`: the summation map `ρ`,
-- its value rule, its range, the faithful disjoint-only isomorphism, and the `IsCompl` companion.
#check @Submodule.internalDirectSumMap
#check @Submodule.internalDirectSumMap_apply
#check @Submodule.range_internalDirectSumMap
#check @Submodule.internalDirectSumEquiv
#check @Submodule.internalDirectSumEquiv_apply
#check @Submodule.internalDirectSumOfDisjoint
#check @Submodule.internalDirectSumOfDisjoint_apply
