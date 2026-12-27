/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

@[expose] public section

noncomputable section

open scoped NumberField

universe u

namespace NumberField.Units

variable (L : Type u) [Field L] [NumberField L]

noncomputable def placeUnit (q : InfinitePlace L) : (𝓞 L)ˣ :=
  Classical.choose (dirichletUnitTheorem.exists_unit L q)

end NumberField.Units
