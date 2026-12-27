/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Theorem_9_30_SelfDuality

/-! # Theorem 9.20 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace CharacterGroup

theorem nonempty_mulEquiv_self_of_finite (A : Type u) [CommGroup A] [Finite A] :
    Nonempty (characterGroup A ≃* A) :=
  ⟨monoidHomMulEquivSelfOfFinite A⟩

end CharacterGroup
