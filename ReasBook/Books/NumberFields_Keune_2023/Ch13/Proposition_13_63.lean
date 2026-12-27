/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_63_RelativeNorm

@[expose] public section

open scoped NumberField nonZeroDivisors IsMulCommutative

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def normSubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Subgroup 𝔪.coprimeSubgroup :=
  ((𝔪.induce L).coprimeSubgroup.map (relNorm K L)).subgroupOf 𝔪.coprimeSubgroup

def relativeRaySubgroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : Subgroup 𝔪.coprimeSubgroup :=
  𝔪.normSubgroup L ⊔ 𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup

abbrev RelativeRayClassGroup (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : Type u :=
  𝔪.coprimeSubgroup ⧸ 𝔪.relativeRaySubgroup L

def RelativeRayClassGroup.mk (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] : 𝔪.coprimeSubgroup →* RelativeRayClassGroup 𝔪 L :=
  QuotientGroup.mk' (𝔪.relativeRaySubgroup L)

def normHom (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : (𝔪.induce L).coprimeSubgroup →* 𝔪.coprimeSubgroup :=
  ((relNorm K L).comp (𝔪.induce L).coprimeSubgroup.subtype).codRestrict 𝔪.coprimeSubgroup
    fun I ↦ relNorm_mem_coprimeSubgroup 𝔪 I.2

def transfer (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] : RayClassGroup (𝔪.induce L) →* RayClassGroup 𝔪 :=
  QuotientGroup.map ((𝔪.induce L).raySubgroup.subgroupOf (𝔪.induce L).coprimeSubgroup)
    (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup) (normHom 𝔪 L) (by
      intro I hI
      exact relNorm_mem_raySubgroup 𝔪 (L := L) (I := I.val) hI)

theorem transfer_mk (𝔪 : Modulus K) (L : Type u) [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] (I : (𝔪.induce L).coprimeSubgroup) :
    transfer 𝔪 L (RayClassGroup.mk (𝔪.induce L) I) = RayClassGroup.mk 𝔪 (normHom 𝔪 L I) := rfl

instance instIsMulCommutativeRayClassGroup (𝔪 : Modulus K) : IsMulCommutative 𝔪.RayClassGroup :=
  IsMulCommutative.of_comm fun a b ↦ mul_comm a b

end Modulus

end NumberField
