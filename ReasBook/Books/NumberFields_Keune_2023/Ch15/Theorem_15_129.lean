/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Exercise_15_98_Transfer
public import NumberFields_Keune_2023.Ch15.Remark_15_120

/-! # Theorem 15.73 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace Subgroup

variable {G : Type u} [Group G]

theorem transfer_commutator_trivial [Finite G] :
    Subgroup.transfer (_root_.commutator G) = 1 :=
  Subgroup.transfer_commutator_eq_one

end Subgroup
