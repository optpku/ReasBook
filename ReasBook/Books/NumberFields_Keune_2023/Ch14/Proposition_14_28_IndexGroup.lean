/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Proposition_14_28_ArtinClassGroup
public import Mathlib.RingTheory.Norm.Defs

@[expose] public section

open scoped NumberField nonZeroDivisors

open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

def normUnitsSubgroup (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Subgroup Kˣ :=
  MonoidHom.range (Units.map (Algebra.norm K : L →* K))

abbrev unitsNormQuotient (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : Type u :=
  Kˣ ⧸ normUnitsSubgroup K L

abbrev idealNormImage (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : Subgroup (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
  MonoidHom.range (Units.map (relativeIdealNorm K L))

abbrev idealNormQuotient (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : Type u :=
  (FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ idealNormImage K L

end NumberField

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def normUnitsOneModSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : Subgroup Kˣ :=
  normUnitsSubgroup K L ⊔ 𝔪.oneModSubgroup

abbrev artinUnitQuotient (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : Type u :=
  Kˣ ⧸ normUnitsOneModSubgroup 𝔪 L

def oneModNormSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : Subgroup 𝔪.oneModSubgroup :=
  (normUnitsSubgroup K L).subgroupOf 𝔪.oneModSubgroup

abbrev oneModQuotient (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] : Type u :=
  𝔪.oneModSubgroup ⧸ oneModNormSubgroup 𝔪 L

def rayNormSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Subgroup 𝔪.raySubgroup :=
  (((𝔪.normIdealSubgroup L).map 𝔪.coprimeSubgroup.subtype) ⊓ 𝔪.raySubgroup).subgroupOf
    𝔪.raySubgroup

abbrev rayQuotient (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Type u :=
  𝔪.raySubgroup ⧸ rayNormSubgroup 𝔪 L

end Modulus

end NumberField
