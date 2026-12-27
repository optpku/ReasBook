/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_34_Openness

/-! # Lemma 20.22 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

theorem rayIdeleSubgroup_isOpen (𝔪 : Modulus K) :
    IsOpen (𝔪.rayIdeleSubgroup : Set (IdeleGroup K)) :=
  𝔪.rayIdeleOpenSubgroup_isOpen

end Modulus

end NumberField
