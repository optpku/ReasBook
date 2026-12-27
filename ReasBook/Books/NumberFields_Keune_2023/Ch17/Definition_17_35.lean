/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Definition_17_35_UpperNumbering
public import NumberFields_Keune_2023.Ch17.Notation_17_28
public import NumberFields_Keune_2023.Ch17.Theorem_17_111_UpperRamification

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

section UpperNumbering

variable (F : Type u) [Field F] (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]

def upperRamificationGroup (ψ : ℝ → ℝ) (x : ℝ) : Subgroup Gal(E/F) :=
  NumberField.Ramification.upperRamificationAt (ramificationGroupAt F E) ψ x

end UpperNumbering

end Ramification

end NumberField
