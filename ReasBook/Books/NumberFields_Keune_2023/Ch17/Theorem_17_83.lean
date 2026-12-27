/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Valuation.Extension
public import NumberFields_Keune_2023.Ch17.Proposition_17_82
public import NumberFields_Keune_2023.Ch17.Theorem_17_77

/-! # Theorem 17.37 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open scoped BigOperators
open NumberField.Ramification

private theorem sum_range_to_Ioc_int (B : ℕ) (d : ℤ → ℝ) :
    (∑ i ∈ Finset.range (B + 1), d (i : ℤ)) = ∑ j ∈ Finset.Ioc (-1 : ℤ) (B : ℤ), d j := by
  apply Finset.sum_nbij (fun i : ℕ ↦ (i : ℤ))
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  · intro i _ j _ hij
    change (i : ℤ) = (j : ℤ) at hij
    exact_mod_cast hij
  · intro j hj
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hj
    exact ⟨j.toNat, Finset.mem_range.mpr (by omega), Int.toNat_of_nonneg (by omega)⟩
  · intro i hi
    rfl

theorem local_different_exponent_eq_upper_ramification_sum
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    [IsDedekindDomain (ValuativeRel.valuation E).valuationSubring]
    (ψ : ℤ → ℤ) (hψ : ∀ n : ℤ, -1 ≤ n → herbrandPhi F E (ψ n) = (n : ℝ))

    (hbreak : ∀ x : ℝ, inverseHerbrandHasBreak (psi (herbrandPhiHomeomorph F E)) x →
      ∃ m : ℤ, x = (m : ℝ))

    :
    let V := ramificationFiltration F E
    let W := upperRamification V ψ
    (differentExponent F E : ℝ) =
      (Nat.card (V 0) : ℝ) * ∑' i : ℕ, (1 - 1 / (Nat.card (W (i : ℤ)) : ℝ)) := by
  classical
  dsimp only
  let V := ramificationFiltration F E
  let c (j : ℤ) : ℝ := Nat.card (V j)
  obtain ⟨N,hN⟩ := exists_ramificationFiltration_eq_bot (F := F) (E := E)
  let B := (ψ (N : ℤ)).toNat
  have hBnonneg : 0 ≤ ψ (N : ℤ) := (Int.natCast_nonneg N).trans (int_le_inverseHerbrand F E ψ hψ N)
  have hB : (B : ℤ) = ψ (N : ℤ) := Int.toNat_of_nonneg hBnonneg
  have hBn : N ≤ B := by have h := int_le_inverseHerbrand F E ψ hψ N; omega
  have hfin₁ : ∀ i : ℕ, i ∉ Finset.range (B + 1) → Nat.card (V (i : ℤ)) - 1 = 0 := by
    intro i hi
    have hi' : N ≤ i := by simp only [Finset.mem_range] at hi; omega
    change Nat.card (ramificationFiltration F E (i : ℤ)) - 1 = 0
    simp [hN i hi']
  have hfin₂ : ∀ i : ℕ, i ∉ Finset.range (N + 1) →
      1 - 1 / c (ψ (i : ℤ)) = 0 := by
    intro i hi
    have hi' : N ≤ i := by simp only [Finset.mem_range] at hi; omega
    have hpsi : (i : ℤ) ≤ ψ (i : ℤ) := int_le_inverseHerbrand F E ψ hψ i
    have he : V (ψ (i : ℤ)) = ⊥ := by
      have hh_nonneg : 0 ≤ ψ (i : ℤ) := by omega
      have hh := hN (ψ (i : ℤ)).toNat (by omega)
      rwa [Int.toNat_of_nonneg hh_nonneg] at hh
    change 1 - 1 / (Nat.card (V (ψ (i : ℤ))) : ℝ) = 0
    simp [he]
  change (differentExponent F E : ℝ) = c 0 * ∑' i : ℕ, (1 - 1 / c (ψ (i : ℤ)))
  rw [local_different_exponent_eq_ramification_sum F E, tsum_eq_sum hfin₁, tsum_eq_sum hfin₂]
  rw [Nat.cast_sum, Finset.mul_sum]
  simp_rw [Nat.cast_sub (Nat.card_pos : 1 ≤ Nat.card (V _)), Nat.cast_one]
  rw [sum_range_to_Ioc_int B (fun j ↦ c j - 1), hB]
  rw [show (∑ j ∈ Finset.Ioc (-1) (ψ (N : ℤ)), (c j - 1)) =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.Ioc (ψ ((i : ℤ) - 1)) (ψ (i : ℤ)), (c j - 1) by
    rw [sum_Ioc_eq_sum_upper_intervals F E ψ hψ (fun j ↦ c j - 1),
      show ((N + 1 : ℕ) : ℤ) - 1 = (N : ℤ) by omega]]
  apply Finset.sum_congr rfl
  intro i _
  exact lower_ramification_sum_over_upper_interval F E ψ hψ hbreak i

end NumberFieldText.Ch17
