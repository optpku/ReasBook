/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs

@[expose] public section

universe u

noncomputable section

open scoped NumberField

namespace NumberField

def realCyclotomicGenerator (L : Type u) [Field L] (ζ : L) : L :=
  ζ + ζ⁻¹

theorem realCyclotomicGenerator_def (L : Type u) [Field L] (ζ : L) :
    realCyclotomicGenerator L ζ = ζ + ζ⁻¹ := rfl

def realCyclotomicField (L : Type u) [Field L] [Algebra ℚ L] (ζ : L) :
    IntermediateField ℚ L :=
  IntermediateField.adjoin ℚ {realCyclotomicGenerator L ζ}

theorem realCyclotomicField_def (L : Type u) [Field L] [Algebra ℚ L] (ζ : L) :
    realCyclotomicField L ζ = IntermediateField.adjoin ℚ {realCyclotomicGenerator L ζ} := rfl

end NumberField
