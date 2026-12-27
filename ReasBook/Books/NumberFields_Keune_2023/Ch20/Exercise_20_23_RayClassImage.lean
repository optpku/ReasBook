/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Notation_20_27_IdeleClassGroup
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Idele
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

open _root_.NumberField

scoped notation3 "C(" K ")" => _root_.NumberField.IdeleClassGroup K

def ideleClassGroupToModulus (𝔪 : Modulus K) :
    C(K) →* 𝔪.IdeleClassGroup :=
  QuotientGroup.map (principalIdeleSubgroup K) (principalIdeleSubgroup K ⊔ 𝔪.rayIdeleSubgroup)
    (MonoidHom.id (IdeleGroup K)) le_sup_left

def ideleClassGroupToRayClassGroup (𝔪 : Modulus K)
    (Φ : 𝔪.RayClassGroup ≃* 𝔪.IdeleClassGroup) :
    C(K) →* 𝔪.RayClassGroup :=
  Φ.symm.toMonoidHom.comp (ideleClassGroupToModulus 𝔪)

end Modulus

end NumberField
