/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_32_Integrality
public import NumberFields_Keune_2023.Ch17.Notation_17_28

/-! # Lemma 17.8 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable {F : Type u} [Field F] {E : Type u} [Field E] [ValuativeRel E] [Algebra F E]
  [FiniteDimensional F E]

theorem psi_natCast_mem_nat (v : ℕ) :
    ∃ k : ℕ, psi (herbrandPhiHomeomorph F E) (v : ℝ) = (k : ℝ) := by
  obtain ⟨k, hk⟩ := psi_herbrandPhi_natCast_isInteger (F := F) (E := E) v
  have hn := psi_herbrandPhi_natCast_nonneg (F := F) (E := E) v
  rw [hk] at hn
  have hk0 : 0 ≤ k := by exact_mod_cast hn
  refine ⟨k.toNat, ?_⟩
  rw [hk, ← Int.cast_natCast, Int.toNat_of_nonneg hk0]

theorem psi_herbrandPhi_natCast_apply (v : ℕ) :
    herbrandPhi F E (psi (herbrandPhiHomeomorph F E) (v : ℝ)) = (v : ℝ) := by
  exact herbrandPhiHomeomorph_symm_apply F E (v : ℝ)

end Ramification

end NumberField
