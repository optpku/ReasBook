/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_52_Places
public import NumberFields_Keune_2023.Ch12.Remark_12_51_PlaceUnit

@[expose] public section

noncomputable section

open scoped NumberField

universe u v

namespace NumberField.Units

open NumberField.InfinitePlace

variable (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
  [Algebra.IsAlgebraic K L] [NumberField L]

noncomputable def unitAbove (p : InfinitePlace K) : (𝓞 L)ˣ :=
  placeUnit L (placeAbove K L p)

end NumberField.Units
