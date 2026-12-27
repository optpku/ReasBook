/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_13_ClassField
public import NumberFields_Keune_2023.Ch13.Definition_13_67
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import NumberFields_Keune_2023.Ch19.Example_19_69_Conorm
public import Mathlib.Data.Finite.Defs
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

universe u

namespace NumberField

def IsClassField (K : Type u) [Field K] [NumberField K] (HK : Type u) [CommGroup HK]
    (X : Subgroup HK) (L : Type u) [Field L] [NumberField L] [Algebra K L] : Prop :=
  Finite X ∧ FiniteDimensional K L ∧ IsAbelianGalois K L ∧
    ∃ (HL : Type u) (_ : Group HL) (ι : Type u) (_ : Preorder ι) (_ : IsDirectedOrder ι),
      ∃ S : ConormSystem K L HK HL ι, S.HLK = X

variable {K : Type u} [Field K] [NumberField K] {HK : Type u} [CommGroup HK] {X : Subgroup HK}
  {L : Type u} [Field L] [NumberField L] [Algebra K L]

def IsClassFieldFor (K : Type u) [Field K] [NumberField K]
    (X : Subgroup (Modulus.globalRayCharacters K))
    (L : Type u) [Field L] [NumberField L] [Algebra K L] : Prop :=
  Finite X ∧ (∃ h : FiniteDimensional K L,
    letI := h
    IsAbelianGalois K L ∧ DirichletCharKernel K L = X)

def HasClassFieldFor (K : Type u) [Field K] [NumberField K]
    (X : Subgroup (Modulus.globalRayCharacters K)) : Prop :=
  ∃ (L : IntermediateField K (AlgebraicClosure K)) (hL : NumberField L),
    letI := hL
    IsClassFieldFor K X L

end NumberField
