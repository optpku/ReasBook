/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_42
public import Mathlib.NumberTheory.Cyclotomic.Basic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain
namespace NumberField.NFCyclo
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  [FiniteDimensional K L] [IsAbelianGalois K L]

lemma canonical (a : unramifiedIdealGroup K L) :
    full K L a.val = canonicalArtinMap a := by
  have he := (generalizedArtinMap_exists_unique K L).unique
    (GeneralizedArtinMap.fromFrobenius K L).map_primeIdealUnit
    (canonicalGeneralizedArtinMap (K := K) (L := L)).map_primeIdealUnit
  exact congrArg (fun f : unramifiedIdealGroup K L →* Abelianization Gal(L/K) =>
    (Abelianization.equivOfComm (H := Gal(L/K))).symm (f a)) he

set_option maxHeartbeats 1400000 in
lemma subfield (m : Modulus K) (h : m.IsArtinMapFor L (full K L))
    (E : IntermediateField K L) :
    m.IsArtinMapFor E (full K E) := by
  apply full_artin
  · intro p hp
    exact h.1.1 p (fun hu => hp (isUnramifiedIn_intermediateField_of_isUnramifiedIn E p hu))
  · intro I hI
    let a : unramifiedIdealGroup K L :=
      ⟨I,coprimeSubgroup_le_unramifiedIdealGroup m h.1.1 (NFRay.ray_coprime m hI)⟩
    let b := Subgroup.inclusion (unramifiedIdealGroup_le_intermediateField E) a
    have ha : canonicalArtinMap a = 1 := (canonical a).symm.trans (h.1.2 hI)
    change full K E b.val = 1
    rw [canonical,show canonicalArtinMap b = _ from canonicalArtinMap_restrict_intermediateField E a,
      ha,map_one]

lemma prime (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (q : Ideal.primesOver p.asIdeal (𝓞 L)) [Finite (𝓞 L ⧸ q.1)] :
    full K L (HeightOneSpectrum.primeIdealUnit K p) = arithFrobAt (𝓞 K) Gal(L/K) q.1 :=
  abelianIdealArtinMap_apply_prime (GeneralizedArtinMap.fromFrobenius K L) p hp q
end NumberField.NFCyclo
