/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Definition_11_40_PrincipalUnitPower

/-! # Lemma 11.24 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Filter Topology
open scoped WithZero

universe u

namespace ValuationSubring

variable {F : Type u} [Field F] [ValuativeRel F] [UniformSpace F] [IsUniformAddGroup F]
  [IsNonarchimedeanLocalField F]

variable (v : Valuation F ℤᵐ⁰) [v.Compatible] {p : ℕ} [Fact p.Prime]
  [CharP (IsLocalRing.ResidueField v.valuationSubring) p]

theorem principalUnitGroup_tendsto_zpow (α : v.valuationSubring.principalUnitGroup)
    {zₙ : ℕ → ℤ} {z : ℤ_[p]}
    (hz : Tendsto (fun n : ℕ ↦ ((zₙ n : ℤ) : ℤ_[p])) atTop (𝓝 z)) :
    Tendsto (fun n : ℕ ↦ α ^ (zₙ n))
      atTop (𝓝 (principalUnitGroup.zpow v z α)) :=
  principalUnitGroup.zpow_tendsto_of_approx v α hz

theorem principalUnitGroup_zpow_limit_eq (α : v.valuationSubring.principalUnitGroup)
    {zₙ z'ₙ : ℕ → ℤ} {z : ℤ_[p]}
    (hz : Tendsto (fun n : ℕ ↦ ((zₙ n : ℤ) : ℤ_[p])) atTop (𝓝 z))
    (hz' : Tendsto (fun n : ℕ ↦ ((z'ₙ n : ℤ) : ℤ_[p])) atTop (𝓝 z))
    {X X' : v.valuationSubring.principalUnitGroup}
    (hX : Tendsto (fun n : ℕ ↦ α ^ (zₙ n)) atTop (𝓝 X))
    (hX' : Tendsto (fun n : ℕ ↦ α ^ (z'ₙ n)) atTop (𝓝 X')) :
    X' = X := by
  have h₁ := tendsto_nhds_unique hX (principalUnitGroup_tendsto_zpow v α hz)
  have h₂ := tendsto_nhds_unique hX' (principalUnitGroup_tendsto_zpow v α hz')
  exact h₂.trans h₁.symm

end ValuationSubring
