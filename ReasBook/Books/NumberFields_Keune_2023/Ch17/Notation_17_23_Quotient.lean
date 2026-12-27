/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Notation_17_16_Quotient
public import NumberFields_Keune_2023.Ch17.Proposition_17_24_RealIndex
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G]

def ramificationQuotientAt (H : Subgroup G) [H.Normal] (V : ℝ → Subgroup G) (x : ℝ) :
    Subgroup (G ⧸ H) :=
  Subgroup.map (QuotientGroup.mk' H) (V x)

section IntegerBridge

variable (F : Type u) [Field F] (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]

end IntegerBridge

end Ramification

end NumberField
