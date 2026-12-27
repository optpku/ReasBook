/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Exponent

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

set_option maxHeartbeats 1500000 in
/-- The exponents on the two sides of a single positive or tame break. -/
lemma before_break (ℓ t i : ℕ) (hl : 1 < ℓ) (hi : i ≤ t) :
    i ≤ ((t+1)*(ℓ-1)+i) / ℓ ∧ i+1 ≤ ((t+1)*(ℓ-1)+(i+1)) / ℓ ∧
      (i ≠ t → i+1 ≤ ((t+1)*(ℓ-1)+i) / ℓ) := by
  have hp : 0 < ℓ := by omega
  have h := Nat.mul_le_mul_right (ℓ-1) (show i+1 ≤ t+1 by omega)
  have hd : (i+1)*(ℓ-1) + (i+1) = (i+1)*ℓ := by
    rw [← Nat.mul_succ, show (ℓ-1).succ = ℓ by omega]
  simp only [Nat.le_div_iff_mul_le hp]
  have hd₀ : i*(ℓ-1)+i = i*ℓ := by
    rw [← Nat.mul_succ, show (ℓ-1).succ = ℓ by omega]
  have h₀ := Nat.mul_le_mul_right (ℓ-1) (show i ≤ t+1 by omega)
  refine ⟨by omega,by omega,?_⟩
  intro hn
  have hh := Nat.mul_le_mul_right (ℓ-1) (show i+1+1 ≤ t+1 by omega)
  rw [Nat.succ_mul (i+1)] at hh
  omega

set_option maxHeartbeats 1500000 in
lemma after_break (ℓ t i : ℕ) (hl : 1 < ℓ) (hi : t < i) :
    let s := t + ℓ*(i-t)
    i+1 ≤ s ∧ ((t+1)*(ℓ-1)+s) / ℓ = i ∧ i+1 ≤ ((t+1)*(ℓ-1)+(s+1)) / ℓ := by
  let s := t + ℓ*(i-t)
  have hp : 0 < ℓ := by omega
  have hd : (t+1)*(ℓ-1) + (s+1) = (i+1)*ℓ := by
    dsimp [s]
    have h₁ : (t+1)*(ℓ-1) + (t+1) = (t+1)*ℓ := by
      rw [← Nat.mul_succ,show (ℓ-1).succ = ℓ by omega]
    calc
      _ = ((t+1)*(ℓ-1) + (t+1)) + (i-t)*ℓ := by ring
      _ = (i+1)*ℓ := by rw [h₁,← Nat.add_mul,show t+1+(i-t) = i+1 by omega]
  have h₅ := Nat.mul_le_mul_right (i-t) (show 2 ≤ ℓ by omega)
  change i+1 ≤ s ∧ ((t+1)*(ℓ-1)+s) / ℓ = i ∧ i+1 ≤ ((t+1)*(ℓ-1)+(s+1)) / ℓ
  refine ⟨by dsimp [s];omega,?_,(Nat.le_div_iff_mul_le hp).mpr hd.ge⟩
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hp,Nat.succ_eq_add_one]
    omega
  · rw [Nat.le_div_iff_mul_le hp]
    rw [Nat.succ_mul i ℓ] at hd
    omega

end NumberField.Ramification.NormSteps
