/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable {G : Type u} [Group G]

def ramificationQuotient (H : Subgroup G) [H.Normal] (V : ℤ → Subgroup G) (i : ℤ) :
    Subgroup (G ⧸ H) :=
  Subgroup.map (QuotientGroup.mk' H) (V i)

end Ramification

end NumberField
