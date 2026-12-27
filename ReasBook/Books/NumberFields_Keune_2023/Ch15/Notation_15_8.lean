/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.GroupTheory.NthTorsion

@[expose] public section

universe u

namespace Subgroup

variable {A : Type u} [CommGroup A]

/-- The defining condition: `a` lies in `_n A` exactly when `a ^ n = 1`. -/
example {n : ℕ} {a : A} : a ∈ Subgroup.nthTorsion n ↔ a ^ n = 1 :=
  Iff.rfl

end Subgroup
