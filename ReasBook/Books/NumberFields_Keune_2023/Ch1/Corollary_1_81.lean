/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

universe u

open Module

open scoped NumberField

namespace NumberField

theorem exists_basis_mem_ringOfIntegers (K : Type u) [Field K] [NumberField K] :
    ∃ b : Basis (Fin (Module.finrank ℚ K)) ℚ K, ∀ i, IsIntegral ℤ (b i) := by
  classical
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (integralBasis K)).symm
  refine ⟨(integralBasis K).reindex e, fun i => ?_⟩
  rw [Basis.reindex_apply, integralBasis_apply]
  exact RingOfIntegers.isIntegral_coe _

end NumberField
