/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Cyclic
public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import NumberFields_Keune_2023.Ch15.Proposition_15_12_GaloisAction
public import NumberFields_Keune_2023.Ch15.Proposition_15_95_Frobenius
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Theorem 14.16 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

open NFReciprocity NFChange ArtinAtModulus
open scoped IsMulCommutative
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000 in
theorem exists_isRamificationModulus_and_isArtinClassIso
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hsurj : Function.Surjective φ)
    (hfrob : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal →
      Abelianization.of (φ (HeightOneSpectrum.primeIdealUnit K 𝔭)) =
        generalizedFrobenius K L 𝔭) :
    ∃ 𝔪 : Modulus K, 𝔪.IsRamificationModulus L ∧
      ∃ e : 𝔪.artinClassGroup L ≃* Gal(L/K), 𝔪.IsArtinClassIso L φ e := by
  classical
  obtain ⟨m,hr,hm⟩ := NFReciprocity.abelian K L (by
    intro E _ _ _ _ _ _
    exact exact_support (K := K) (L := E) fun d h e => cyclic_level d h e)
  obtain ⟨e,he⟩ := NFReciprocity.iso m (full K L) hm
  refine ⟨m,hr,e,fun I => (he I).trans ?_⟩
  let Φ : GeneralizedArtinMap K L :=
    ⟨Abelianization.of.comp (φ.comp (unramifiedIdealGroup K L).subtype),hfrob⟩
  have h := (generalizedArtinMap_exists_unique K L).unique
    (GeneralizedArtinMap.fromFrobenius K L).map_primeIdealUnit Φ.map_primeIdealUnit
  let J : unramifiedIdealGroup K L :=
    ⟨I.val,coprimeSubgroup_le_unramifiedIdealGroup m hm.1.1 I.property⟩
  change (Abelianization.equivOfComm (H := Gal(L/K))).symm
    ((GeneralizedArtinMap.fromFrobenius K L).toFun J) = _
  rw [h]
  exact (Abelianization.equivOfComm (H := Gal(L/K))).symm_apply_apply (φ I.val)

end Modulus

end NumberField
