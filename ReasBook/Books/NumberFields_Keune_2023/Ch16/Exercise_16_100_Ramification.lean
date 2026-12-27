/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section

noncomputable section

open scoped Pointwise

universe u v

namespace LocalField

section Inertia

variable (F : Type u) (E : Type v) [Field F] [Field E] [ValuativeRel E] [Algebra F E]

def inertiaSubgroup : Subgroup Gal(E/F) :=
  (ValuationSubring.inertiaSubgroup F (ValuativeRel.valuation E).valuationSubring).map
    (ValuationSubring.decompositionSubgroup F
      (ValuativeRel.valuation E).valuationSubring).subtype

def inertiaField : IntermediateField F E := IntermediateField.fixedField (inertiaSubgroup F E)

def ramificationIdx : ℕ := Module.finrank (inertiaField F E) E

end Inertia

end LocalField
