/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Lemma_7_103_OrbitStabilizer

/-! # Lemma 7.52 · Keune, *Number Fields* -/

@[expose] public section

open MulAction.orbitRel.Quotient (orbit)

universe u

namespace QuotientGroup

variable {G : Type u} [Group G]

theorem rightCosetOrbitMk_ncard_eq_relIndex (H Z : Subgroup G) [Z.FiniteIndex] (σ : G) :
    (orbit (rightCosetOrbitMk H Z σ)).ncard = (H.map (MulAut.conj σ⁻¹) ⊓ Z).relIndex Z := by
  rw [orbit_rightCosetOrbitMk]
  exact orbit_ncard_eq_relIndex H Z σ

end QuotientGroup
