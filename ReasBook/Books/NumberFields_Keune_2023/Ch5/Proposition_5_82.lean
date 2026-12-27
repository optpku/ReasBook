/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.CMField

/-! # Proposition 5.48 · Keune, *Number Fields* -/

@[expose] public section

universe u

open NumberField NumberField.Units
open scoped NumberField

namespace NumberField.IsCMField

noncomputable section

variable (K : Type u) [Field K] [NumberField K] [IsCMField K]

theorem realUnits_sup_torsion_eq_comap_powMonoidHom_range :
    realUnits K ⊔ torsion K =
      Subgroup.comap (unitsMulComplexConjInv K)
        (powMonoidHom 2 : torsion K →* torsion K).range := by
  rw [← map_unitsMulComplexConjInv_torsion K, ← unitsMulComplexConjInv_ker K,
    Subgroup.comap_map_eq]
  exact sup_comm _ _

theorem mem_realUnits_sup_torsion_iff (u : (𝓞 K)ˣ) :
    u ∈ realUnits K ⊔ torsion K ↔
      unitsMulComplexConjInv K u ∈ (powMonoidHom 2 : torsion K →* torsion K).range := by
  rw [realUnits_sup_torsion_eq_comap_powMonoidHom_range K]
  rfl

theorem indexRealUnits_le_two : indexRealUnits K ≤ 2 := by
  rcases indexRealUnits_eq_one_or_two K with h | h <;> omega

end

end NumberField.IsCMField
