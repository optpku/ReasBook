/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch16.Remark_16_107_Characters
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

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

def rayClassNormSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Subgroup 𝔪.RayClassGroup :=
  (𝔪.normSubgroup L).map (RayClassGroup.mk 𝔪)

def rayClassArtinHom (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    (φ : (FractionalIdeal (𝓞 K)⁰ K)ˣ →* Gal(L/K)) (hφ : 𝔪.IsArtinMapFor L φ) :
    𝔪.RayClassGroup →* Gal(L/K) :=
  QuotientGroup.lift (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)
    (φ.comp 𝔪.coprimeSubgroup.subtype) (by
      intro 𝔰 h𝔰
      exact IsFor.raySubgroup_le_ker (IsArtinMapFor.isFor 𝔪 L hφ) h𝔰)

end Modulus

end NumberField
