/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_116
public import NumberFields_Keune_2023.Ch13.Lemma_13_119
public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Codes

@[expose] public noncomputable section
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFChange
open ArtinAtModulus Modulus
universe u
set_option backward.isDefEq.respectTransparency false
variable (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

def full : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K) :=
  let evaluate := Finsupp.liftAddHom fun p : HeightOneSpectrum (𝓞 K) =>
    zmultiplesHom (Additive (Abelianization Gal(L/K))) (Additive.ofMul (generalizedFrobenius K L p))
  (Abelianization.equivOfComm (H := Gal(L/K))).symm.toMonoidHom.comp
    (evaluate.toMultiplicativeLeft.comp (FractionalIdeal.countEquiv K).toMonoidHom)

variable {K L}
set_option maxHeartbeats 1500000 in
lemma full_artin (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (h : m.raySubgroup ≤ (full K L).ker) : m.IsArtinMapFor L (full K L) := by
  refine ⟨⟨hm,h⟩,?_,?_⟩
  · intro σ
    obtain ⟨a,ha⟩ := restrictedArtinMap_surjective (GeneralizedArtinMap.fromFrobenius K L) m hm σ
    exact ⟨a.val,ha⟩
  · intro p hp
    let a : unramifiedIdealGroup K L :=
      ⟨HeightOneSpectrum.primeIdealUnit K p,primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩
    rw [← generalizedArtinFrobeniusHom_prime K L p hp]
    exact (Abelianization.equivOfComm (H := Gal(L/K))).apply_symm_apply
      (generalizedArtinFrobeniusHom K L a)

set_option maxHeartbeats 1500000 in
lemma agree (m : Modulus K) (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K))
    (h : m.IsArtinMapFor L φ) (I : m.coprimeSubgroup) : full K L I.val = φ I.val := by
  let Φ : GeneralizedArtinMap K L :=
    ⟨Abelianization.of.comp (φ.comp (unramifiedIdealGroup K L).subtype),h.2.2⟩
  have he := (generalizedArtinMap_exists_unique K L).unique
    (GeneralizedArtinMap.fromFrobenius K L).map_primeIdealUnit Φ.map_primeIdealUnit
  let J : unramifiedIdealGroup K L :=
    ⟨I.val,coprimeSubgroup_le_unramifiedIdealGroup m h.1.1 I.property⟩
  change (Abelianization.equivOfComm (H := Gal(L/K))).symm
    ((GeneralizedArtinMap.fromFrobenius K L).toFun J) = _
  rw [he]
  exact (Abelianization.equivOfComm (H := Gal(L/K))).symm_apply_apply (φ I.val)

end NumberField.NFChange
