/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_42_Inertia
public import NumberFields_Keune_2023.Ch14.Proposition_14_42_Canonical
public import NumberFields_Keune_2023.Ch13.Lemma_13_118
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm

/-! # Proposition 14.11 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

namespace NumberField.Modulus

universe u

open scoped IsMulCommutative
open ArtinAtModulus NFChange
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1800000 in
/-- A modulus for E/K induces one for the base change M/F, where M is the
compositum of E and F. Restriction of the Artin map is given by ideal norm. -/
theorem isArtinMapFor_baseChange {K M : Type u} [Field K] [Field M]
    [NumberField K] [NumberField M] [Algebra K M] [FiniteDimensional K M]
    (E F : IntermediateField K M) (hEF : E ⊔ F = ⊤)
    [IsAbelianGalois K E] [IsAbelianGalois F M] (m : Modulus K)
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* (E ≃ₐ[K] E)) (hφ : m.IsArtinMapFor E φ) :
    ∃ ψ : (FractionalIdeal (𝓞 F)⁰ F)ˣ →* (M ≃ₐ[F] M),
      (m.induce F).IsArtinMapFor M ψ ∧
        ∀ I : (m.induce F).coprimeSubgroup,
          AlgEquiv.restrictNormalHom E ((ψ I.val).restrictScalars K) = φ (relNorm K F I.val) := by
  have hm := induced_support E F hEF m hφ.1.1
  let Φ : GeneralizedArtinMap K E :=
    ⟨Abelianization.of.comp (φ.comp (unramifiedIdealGroup K E).subtype),hφ.2.2⟩
  let Ψ := GeneralizedArtinMap.fromFrobenius F M
  have hres (I : (m.induce F).coprimeSubgroup) :
      AlgEquiv.restrictNormalHom E ((full F M I.val).restrictScalars K) = φ (relNorm K F I.val) := by
    have h := restrictedArtinMap_baseChange_norm K M F E (by rw [sup_comm,hEF])
      Φ Ψ m hφ.1.1 hm I
    exact h.trans ((Abelianization.equivOfComm (H := Gal(E/K))).symm_apply_apply _)
  refine ⟨full F M,full_artin _ hm ?_,hres⟩
  intro I hI
  apply faithful E F hEF
  exact (hres ⟨I,NFRay.ray_coprime _ hI⟩).trans (hφ.1.2 (relNorm_mem_raySubgroup m hI))

end NumberField.Modulus
