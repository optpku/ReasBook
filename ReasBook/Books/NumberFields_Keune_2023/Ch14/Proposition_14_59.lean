/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Definition_14_57
public import NumberFields_Keune_2023.Ch13.Lemma_13_118
public import NumberFields_Keune_2023.Ch13.Notation_13_110

/-! # Proposition 14.19 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

namespace NumberField.Modulus

universe u

/-- Restriction of automorphisms induces inclusion on the corresponding
character groups. Both dual Artin maps are compared in the common group of
Dirichlet characters modulo m. -/
theorem dualArtinMulEquiv_restrictNormalHom {K L : Type u} [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsAbelianGalois K L] (m : Modulus K) (E : IntermediateField K L)
    (φL : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (L ≃ₐ[K] L))
    (φE : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (E ≃ₐ[K] E))
    (hL : m.IsArtinMapFor L φL) (hE : m.IsArtinMapFor E φE)
    (sL : Function.Surjective (φL.comp m.coprimeSubgroup.subtype))
    (sE : Function.Surjective (φE.comp m.coprimeSubgroup.subtype))
    (ξ : (E ≃ₐ[K] E) →* ℂˣ) :
    (m.dualArtinMulEquiv L φL hL.1 sL (ξ.comp (AlgEquiv.restrictNormalHom E)) :
        DirichletChar K m) =
      (m.dualArtinMulEquiv E φE hE.1 sE ξ : DirichletChar K m) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨I,rfl⟩ := QuotientGroup.mk_surjective x
  change (m.dualArtinMulEquiv L φL hL.1 sL (ξ.comp (AlgEquiv.restrictNormalHom E))).val
    (RayClassGroup.mk m I) = (m.dualArtinMulEquiv E φE hE.1 sE ξ).val (RayClassGroup.mk m I)
  rw [dualArtinMulEquiv_apply, dualArtinMulEquiv_apply]
  have hI : I.val ∈ unramifiedIdealGroup K L :=
    ArtinAtModulus.coprimeSubgroup_le_unramifiedIdealGroup m hL.1.1 I.property
  exact congrArg ξ (artinMap_restrict_intermediateField_apply m E φL φE hL hE ⟨I.val,hI⟩)

end NumberField.Modulus
