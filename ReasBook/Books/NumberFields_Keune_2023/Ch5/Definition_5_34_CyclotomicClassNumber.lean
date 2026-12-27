/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

universe u

open scoped NumberField IntermediateField

namespace NumberField

noncomputable section

noncomputable def cyclotomicClassNumber (p : ℕ) : ℕ :=
  classNumber (CyclotomicField p ℚ)

noncomputable def cyclotomicRealClassNumber (p : ℕ) : ℕ :=
  classNumber (maximalRealSubfield (CyclotomicField p ℚ))

end

end NumberField
