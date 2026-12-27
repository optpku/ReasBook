/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import NumberFields_Keune_2023.Ch17.Theorem_17_111_ArtinImage
public import NumberFields_Keune_2023.Ch17.Theorem_17_111_UpperRamification
public import NumberFields_Keune_2023.Ch17.Lemma_17_108

/-! # Lemma 17.47 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open NumberField.Ramification

theorem upper_artin_image_card
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    [CharZero F] (ϑ : LocalField.ArtinMap F E)
    (ψ : ℤ → ℤ) (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ))

    (i : ℤ) (hi : -1 ≤ i) :
    Nat.card (ϑ.unitFiltrationImage i) =
      Nat.card (upperRamification (ramificationFiltration F E) ψ i) := by
  have h := (ϑ.unitFiltrationImage i).index_mul_card
  have he : (ϑ.unitFiltrationImage i).index = (NormChain.layer F E i).index := by
    rw [ϑ.unitFiltrationImage_def,Subgroup.index_map,ϑ.ker_eq,
      MonoidHom.range_eq_top.mpr ϑ.isSurjective,Subgroup.index_top,mul_one]
    rfl
  rw [he,IsGalois.card_aut_eq_finrank] at h
  exact Nat.eq_of_mul_eq_mul_left (NormChain.layer_pos F E i)
    (h.trans (NormChain.exact_size F E ψ hψ i hi).symm)

theorem upper_artin_image_trivial_iff_upper_ramification_trivial
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    [CharZero F] (ϑ : LocalField.ArtinMap F E)
    (ψ : ℤ → ℤ) (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ))

    (i : ℤ) (hi : -1 ≤ i) :
    LocalField.ArtinMap.unitFiltrationImage ϑ i = ⊥ ↔
      upperRamification (ramificationFiltration F E) ψ i = ⊥ := by
  rw [Subgroup.eq_bot_iff_card,Subgroup.eq_bot_iff_card,upper_artin_image_card F E ϑ ψ hψ i hi]

end NumberFieldText.Ch17
