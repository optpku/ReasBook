/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Induction
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Herbrand
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_PsiRatio
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_UnitFiltration
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Galois.Notation
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.LocalField.Basic

/-! # Lemma 17.44 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

variable {F : Type u} {E : Type u}
variable [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
variable [Algebra F E] [FiniteDimensional F E] [IsGalois F E]

theorem herbrandPhi_int_injective {a b : ℤ}
    (h : herbrandPhi F E (a : ℝ) = herbrandPhi F E (b : ℝ)) : a = b := by
  have hab : (a : ℝ) = (b : ℝ) := (herbrandPhi_strictMono F E).injective h
  exact Int.cast_injective hab

/-- The induction constructs a genuine inverse level for every i ≥ −1.
Injectivity identifies it with any integer representative supplied by the caller.
The index estimate does not require the first inclusion as an extra assumption. -/
theorem norm_estimate_at_inverse (i s : ℤ) (hi : -1 ≤ i)
    (hs : herbrandPhi F E (s : ℝ) = (i : ℝ)) : NormTower.Estimate F E i s := by
  obtain ⟨r,hr⟩ := NormTower.by_degree _ F E rfl i hi
  exact (herbrandPhi_int_injective (hr.2.1.trans hs.symm)) ▸ hr

theorem norm_unitFiltration_subset (ψ : ℤ → ℤ)
    (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i) :
    normUnitFiltration F E (ValuativeRel.valuation E).valuationSubring (ψ i) ≤
      unitFiltration (ValuativeRel.valuation F).valuationSubring i :=
  (norm_estimate_at_inverse i (ψ i) hi (hψ i hi)).2.2.1

theorem norm_unitFiltration_succ_subset (ψ : ℤ → ℤ)
    (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i) :
    normUnitFiltration F E (ValuativeRel.valuation E).valuationSubring (ψ i + 1) ≤
      unitFiltration (ValuativeRel.valuation F).valuationSubring (i + 1) :=
  (norm_estimate_at_inverse i (ψ i) hi (hψ i hi)).2.2.2.1

theorem relIndex_sup_normUnitFiltration_le_psiRatio (ψ : ℤ → ℤ)
    (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ)) (i : ℤ) (hi : -1 ≤ i)
    (hN : normUnitFiltration F E (ValuativeRel.valuation E).valuationSubring (ψ i) ≤
      unitFiltration (ValuativeRel.valuation F).valuationSubring i) :
    ((unitFiltration (ValuativeRel.valuation F).valuationSubring (i + 1) ⊔
        normUnitFiltration F E (ValuativeRel.valuation E).valuationSubring (ψ i)).relIndex
      (unitFiltration (ValuativeRel.valuation F).valuationSubring i) : ℝ) ≤
    psiRatio (ramificationFiltration F E) ψ i :=
  (norm_estimate_at_inverse i (ψ i) hi (hψ i hi)).2.2.2.2

end Ramification

end NumberField
