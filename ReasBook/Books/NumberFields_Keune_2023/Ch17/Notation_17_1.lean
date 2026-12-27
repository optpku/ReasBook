/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.LocalField.Basic

@[expose] public section

noncomputable section

universe u v

namespace LocalField

class IsGaloisCharZeroExtension (F : Type u) (E : Type v) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [Field E] [ValuativeRel E] [TopologicalSpace E] [Algebra F E] : Prop where
  isLocalField_base : IsNonarchimedeanLocalField F
  isLocalField_total : IsNonarchimedeanLocalField E
  charZero_base : CharZero F
  charZero_total : CharZero E
  isGalois : IsGalois F E

instance instIsGaloisCharZeroExtension [Field F] [ValuativeRel F] [TopologicalSpace F]
    [Field E] [ValuativeRel E] [TopologicalSpace E] [Algebra F E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E] [CharZero F] [CharZero E]
    [IsGalois F E] : IsGaloisCharZeroExtension F E :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

end LocalField
