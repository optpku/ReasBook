/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Example_17_46_HasseHerbrand
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Order.Monotone.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

section Filtration

variable (F : Type u) [Field F] (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]

def ramificationFiltration (i : ℤ) : Subgroup Gal(E/F) :=
  (((IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring) ^ (i + 1).toNat).inertia
    ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F)).map
    ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F).subtype

theorem ramificationFiltration_antitone : Antitone (ramificationFiltration F E) := by
  intro i j hij
  apply Subgroup.map_mono
  intro σ hσ x
  exact Ideal.pow_le_pow_right (by omega) (hσ x)

end Filtration

section Herbrand

variable (F : Type u) [Field F] (E : Type u) [Field E] [ValuativeRel E] [Algebra F E]
  [FiniteDimensional F E]

def herbrandPhi (x : ℝ) : ℝ :=
  Ideal.hasseHerbrandPhi (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring)
    ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F) x

theorem herbrandPhi_def (x : ℝ) :
    herbrandPhi F E x =
      Ideal.hasseHerbrandPhi (IsLocalRing.maximalIdeal (ValuativeRel.valuation E).valuationSubring)
        ((ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F) x := rfl

theorem herbrandPhi_neg_one : herbrandPhi F E (-1) = -1 := by
  exact Ideal.hasseHerbrandPhi_of_mem_Icc_neg_one_zero _ _ (-1) (by norm_num)

end Herbrand

end Ramification

end NumberField
