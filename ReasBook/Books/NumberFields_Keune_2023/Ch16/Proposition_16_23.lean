/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_23_NormFactors
public import NumberFields_Keune_2023.Ch16.Proposition_16_8_Automatic
public import NumberFields_Keune_2023.Ch16.Proposition_16_23_NthPowers
public import NumberFields_Keune_2023.Ch16.Theorem_16_25
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.Algebra.Group.Subgroup.Lattice

/-! # Proposition 16.18 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]

theorem normGroup_eq_unitGroup_sup_nthPowerUnits (hunr : IsUnramified F E) (n : ℕ)
    (hn : Module.finrank F E = n) :
    Algebra.normGroup F E =
      (ValuativeRel.valuation F).valuationSubring.unitGroup ⊔ nthPowerUnits F n := by
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) :=
    NFArtin.automatic
  subst n
  apply le_antisymm
  · intro a ha
    obtain ⟨u, hu, v, rfl⟩ := NFUnitNorm.decompose hunr a ha
    exact Subgroup.mul_mem_sup hu (pow_mem_nthPowerUnits v _)
  · apply sup_le (NFUnitNorm.units_le hunr)
    intro a ha
    obtain ⟨v, rfl⟩ := mem_nthPowerUnits_iff.mp ha
    exact NFUnitNorm.norm_pow v

theorem mem_normGroup_iff_exists_unitGroup_mul_pow (hunr : IsUnramified F E) (n : ℕ)
    (hn : Module.finrank F E = n) (a : Fˣ) :
    a ∈ Algebra.normGroup F E ↔
      ∃ u ∈ (ValuativeRel.valuation F).valuationSubring.unitGroup, ∃ v : Fˣ, u * v ^ n = a := by
  rw [normGroup_eq_unitGroup_sup_nthPowerUnits hunr n hn, Subgroup.mem_sup]
  constructor
  · rintro ⟨u, hu, b, hb, rfl⟩
    obtain ⟨v, rfl⟩ := mem_nthPowerUnits_iff.mp hb
    exact ⟨u, hu, v, rfl⟩
  · rintro ⟨u, hu, v, rfl⟩
    exact ⟨u, hu, _, pow_mem_nthPowerUnits v n, rfl⟩

end LocalField
