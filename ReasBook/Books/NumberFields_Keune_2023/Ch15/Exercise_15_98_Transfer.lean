/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Transfer

@[expose] public section

noncomputable section

universe u

namespace Subgroup

variable {G : Type u} [Group G]

noncomputable def transfer (H : Subgroup G) [H.FiniteIndex] :
    Abelianization G →* Abelianization H :=
  Abelianization.lift (MonoidHom.transfer (Abelianization.of : H →* Abelianization H))

/-- The value of the transfer `V_H^G` at the class of `σ ∈ G` is the value at `σ` of mathlib's
transfer homomorphism of the canonical projection `H →* H/H'`. -/
theorem transfer_apply_of (H : Subgroup G) [H.FiniteIndex] (σ : G) :
    transfer H (Abelianization.of σ) =
      MonoidHom.transfer (Abelianization.of : H →* Abelianization H) σ :=
  rfl

end Subgroup
