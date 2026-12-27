/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import NumberFields_Keune_2023.Ch13.Notation_13_110
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Unramified.Locus

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def IsFor (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) : Prop :=
  (∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔪.finitePart) ∧
    𝔪.raySubgroup ≤ φ.ker

/-- The defining conditions of a modulus for `L : K`, exposed together: `𝔪` is a modulus for
`L : K` relative to the Artin map `φ` if and only if every finite prime of `K` ramifying in `L`
divides `𝔪` and the ray group `S_𝔪(K)` is contained in the kernel of `φ`. -/
theorem isFor_iff (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) :
    𝔪.IsFor L φ ↔
      (∀ 𝔭 : HeightOneSpectrum (𝓞 K),
          ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔪.finitePart) ∧
        𝔪.raySubgroup ≤ φ.ker := Iff.rfl

/-- Condition (M1) for a modulus for `L : K`: every finite prime `𝔭` of `K` that ramifies in `L`
divides the finite part of `𝔪`. -/
theorem IsFor.ramified_dvd {𝔪 : Modulus K} {L : Type u} [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (h : 𝔪.IsFor L φ) :
    ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      ¬ Algebra.IsUnramifiedIn (𝓞 L) 𝔭.asIdeal → 𝔭.asIdeal ∣ 𝔪.finitePart := h.1

/-- Condition (M2) for a modulus for `L : K` in subgroup form: the ray group `S_𝔪(K)` is
contained in the kernel of the Artin map `φ`. -/
theorem IsFor.raySubgroup_le_ker {𝔪 : Modulus K} {L : Type u} [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (h : 𝔪.IsFor L φ) :
    𝔪.raySubgroup ≤ φ.ker := h.2

/-- Condition (M2) in pointwise form: every fractional ideal in the ray group `S_𝔪(K)` is killed
by the Artin map `φ`. -/
theorem IsFor.apply_eq_one {𝔪 : Modulus K} {L : Type u} [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]
    {φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)} (h : 𝔪.IsFor L φ)
    {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ} (h𝔞 : 𝔞 ∈ 𝔪.raySubgroup) : φ 𝔞 = 1 := h.2 h𝔞

end Modulus

end NumberField

namespace NumberField.ArtinAtModulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

/-- A modulus for the extension satisfies M1 and its ray subgroup is
annihilated by the Artin map on the prime-to-modulus ideals. -/
def IsArtinModulusFor (Φ : GeneralizedArtinMap K L) (m : Modulus K) : Prop :=
  ∃ hm : ContainsRamifiedPrimes m L,
    ∀ a : m.coprimeSubgroup,
      (a : (FractionalIdeal (𝓞 K)⁰ K)ˣ) ∈ m.raySubgroup →
        restrictedArtinMap Φ m hm a = 1

def IsModulusForExtension (m : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] : Prop :=
  IsArtinModulusFor (canonicalGeneralizedArtinMap (K := K) (L := L)) m

end NumberField.ArtinAtModulus
