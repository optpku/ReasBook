/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open scoped Pointwise

namespace NumberFieldText.Ch7
abbrev AbelianTameDecomposition {G S : Type*} [Group G] [CommRing S] [MulSemiringAction G S]
    (q : Ideal S)
    [(((q ^ 2).inertia G).subgroupOf (MulAction.stabilizer G q)).Normal] : Prop :=
  IsMulCommutative
    ((MulAction.stabilizer G q) ⧸ (((q ^ 2).inertia G).subgroupOf (MulAction.stabilizer G q)))

end NumberFieldText.Ch7
