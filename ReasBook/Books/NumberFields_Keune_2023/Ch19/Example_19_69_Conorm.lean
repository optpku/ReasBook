/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_Modulus
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Order.Directed

@[expose] public section

universe u

namespace NumberField

structure ConormSystem (K L : Type u) [Field K] [Field L] [NumberField K]
    [NumberField L] (HK HL : Type u) [Group HK] [Group HL] (ι : Type u) [Preorder ι]
    [IsDirectedOrder ι] where

  levelK : ι → Modulus K

  levelL : ι → Modulus L

  levelHK : ι → Subgroup HK

  levelHL : ι → Subgroup HL

  levelHK_mono : Monotone levelHK

  levelHL_mono : Monotone levelHL

  conorm : HK →* HL

  conorm_mem_levelHL : ∀ i, ∀ x ∈ levelHK i, conorm x ∈ levelHL i

  levelHK_top : ⊤ ≤ ⨆ i, levelHK i

  levelHL_top : ⊤ ≤ ⨆ i, levelHL i

namespace ConormSystem

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
variable {HK HL : Type u} [Group HK] [Group HL]
variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι]

def ofLevels (levelK : ι → Modulus K) (levelL : ι → Modulus L) (levelHK : ι → Subgroup HK)
    (levelHL : ι → Subgroup HL) (levelHK_mono : Monotone levelHK) (levelHL_mono : Monotone levelHL)
    (conorm : HK →* HL) (conorm_mem_levelHL : ∀ i, ∀ x ∈ levelHK i, conorm x ∈ levelHL i)
    (levelHK_top : ⊤ ≤ ⨆ i, levelHK i) (levelHL_top : ⊤ ≤ ⨆ i, levelHL i) :
    ConormSystem K L HK HL ι where
  levelK := levelK
  levelL := levelL
  levelHK := levelHK
  levelHL := levelHL
  levelHK_mono := levelHK_mono
  levelHL_mono := levelHL_mono
  conorm := conorm
  conorm_mem_levelHL := conorm_mem_levelHL
  levelHK_top := levelHK_top
  levelHL_top := levelHL_top

def levelConorm (S : ConormSystem K L HK HL ι) (i : ι) : S.levelHK i →* S.levelHL i :=
  (S.conorm.comp (S.levelHK i).subtype).codRestrict (S.levelHL i)
    fun x ↦ S.conorm_mem_levelHL i x x.2

def HLK (S : ConormSystem K L HK HL ι) : Subgroup HK :=
  MonoidHom.ker S.conorm

end ConormSystem

end NumberField
