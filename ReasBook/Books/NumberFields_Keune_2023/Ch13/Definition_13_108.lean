/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_95
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative
open IsDedekindDomain

universe u

namespace NumberField.ArtinAtModulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

noncomputable def abelianIdealArtinMap (Φ : GeneralizedArtinMap K L) :
    unramifiedIdealGroup K L →* Gal(L/K) :=
  (Abelianization.equivOfComm (H := Gal(L/K))).symm.toMonoidHom.comp Φ.toFun

/-- The defining value on an unramified prime is its arithmetic Frobenius. -/
theorem abelianIdealArtinMap_apply_prime (Φ : GeneralizedArtinMap K L)
    (p : HeightOneSpectrum (𝓞 K)) (hp : Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal)
    (q : Ideal.primesOver p.asIdeal (𝓞 L)) [Finite (𝓞 L ⧸ q.1)] :
    abelianIdealArtinMap Φ
      ⟨HeightOneSpectrum.primeIdealUnit K p,
        primeIdealUnit_mem_unramifiedIdealGroup K L hp⟩ =
      arithFrobAt (𝓞 K) Gal(L/K) q.1 := by
  have h := (Φ.map_primeIdealUnit p hp).trans (generalizedFrobenius_eq_arithFrobAt K L p q)
  change (Abelianization.equivOfComm (H := Gal(L/K))).symm (Φ.toFun _) = _
  rw [h]
  exact (Abelianization.equivOfComm (H := Gal(L/K))).symm_apply_apply _

/-- The generalized Artin map determined by Frobenius at the unramified primes. -/
noncomputable def canonicalGeneralizedArtinMap : GeneralizedArtinMap K L :=
  ⟨(generalizedArtinMap_exists_unique K L).choose,
    (generalizedArtinMap_exists_unique K L).choose_spec.1⟩

/-- The ordinary Artin map on the fractional ideals supported away from ramified primes. -/
noncomputable def canonicalArtinMap : unramifiedIdealGroup K L →* Gal(L/K) :=
  abelianIdealArtinMap (canonicalGeneralizedArtinMap (K := K) (L := L))

end NumberField.ArtinAtModulus
