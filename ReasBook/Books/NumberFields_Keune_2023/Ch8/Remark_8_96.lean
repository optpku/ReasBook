/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Theorem_7_84_SplitsCompletely
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

noncomputable section

universe u

open scoped NumberField

namespace NumberField

noncomputable def splitsCompletelyPrimes (K L : Type u) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ Ideal.SplitsCompletely p (⊤ : IntermediateField K L)}

end NumberField
