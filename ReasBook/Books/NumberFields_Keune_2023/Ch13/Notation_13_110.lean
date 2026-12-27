/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_108
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm

@[expose] public section

open scoped NumberField
open IsDedekindDomain

universe u

namespace NumberField.ArtinAtModulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L]

/-- The finite part of the modulus contains every prime ramifying in the extension. -/
def ContainsRamifiedPrimes (m : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : Prop :=
  ∀ p : HeightOneSpectrum (𝓞 K),
    ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal → p.asIdeal ∣ m.finitePart

/-- Ideals prime to such a modulus are supported on unramified primes. -/
theorem coprimeSubgroup_le_unramifiedIdealGroup (m : Modulus K)
    (hm : ContainsRamifiedPrimes m L) : m.coprimeSubgroup ≤ unramifiedIdealGroup K L := by
  intro a ha p hp
  exact ha p ((Modulus.finiteExponent_pos_iff_dvd m p).mpr (hm p hp))

noncomputable def restrictedArtinMap [IsAbelianGalois K L]
    (Φ : GeneralizedArtinMap K L) (m : Modulus K) (hm : ContainsRamifiedPrimes m L) :
    m.coprimeSubgroup →* Gal(L/K) :=
  (abelianIdealArtinMap Φ).comp (Subgroup.inclusion (coprimeSubgroup_le_unramifiedIdealGroup m hm))

end NumberField.ArtinAtModulus
