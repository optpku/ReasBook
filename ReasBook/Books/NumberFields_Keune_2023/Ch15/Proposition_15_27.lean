/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Product
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import NumberFields_Keune_2023.Ch15.Proposition_15_27_Valuation
public import NumberFields_Keune_2023.Ch15.Remark_15_26_UnitsQuotient

/-! # Proposition 15.17 · Keune, *Number Fields* -/

open scoped ValuativeRel

@[expose] public section

noncomputable section

namespace NumberField

open NFPower
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1500000 in
theorem card_unitsModNthPowers_eq_pow_residue_valuation (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] (n : ℕ) (hn : n ≠ 0)
    (hζ : (primitiveRoots n K).Nonempty) :
    Nat.card (unitsModNthPowers K n) = n ^ 2 * residueValuationPower K (valuationOfNat K n) := by
  obtain ⟨ζ,hζ⟩ := hζ
  letI : NeZero n := ⟨hn⟩
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  letI := hp.neZero'
  obtain ⟨e⟩ := split_units K
  have ht : Nat.card (powMonoidHom n : Kˣ →* Kˣ).ker = n := hp.card_rootsOfUnity
  change (powMonoidHom n : Kˣ →* Kˣ).range.index = _
  rw [index_split e,unit_factor K n (NeZero.ne _),kernel_split e n hn,ht]
  ring

end NumberField

end
