/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Local
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Flat.TorsionFree

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

section DVR
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]

lemma nonzero_power {I : Ideal A} (hi : I ≠ ⊥) : ∃ k : ℕ, I = maximalIdeal A ^ k := by
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨k,hk⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hi ha
  exact ⟨k,by rw [hk,← Ideal.span_singleton_pow,← ha.maximalIdeal_eq]⟩

lemma exponent_eq {j k : ℕ} (h : maximalIdeal A ^ j = maximalIdeal A ^ k) : j = k := by
  have hd : StrictAnti (fun l : ℕ => maximalIdeal A ^ l) :=
    strictAnti_nat_of_succ_lt (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field A))
  exact hd.injective h

set_option maxHeartbeats 1500000 in
lemma span_of_order {a : A} {j : ℕ} (h : a ∈ maximalIdeal A ^ j)
    (h' : a ∉ maximalIdeal A ^ (j + 1)) :
    Ideal.span {a} = maximalIdeal A ^ j := by
  have hn : Ideal.span {a} ≠ (⊥ : Ideal A) := by
    rw [Ne,Ideal.span_singleton_eq_bot]
    rintro rfl
    exact h' (Ideal.zero_mem _)
  obtain ⟨k,hk⟩ := nonzero_power hn
  rw [← Ideal.span_singleton_le_iff_mem,hk] at h h'
  have hl : j ≤ k := by
    by_contra! hf
    exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field A) k).not_ge
      (h.trans (Ideal.pow_le_pow_right hf))
  have hu : k ≤ j := by
    by_contra! hf
    exact h' (Ideal.pow_le_pow_right hf)
  rwa [le_antisymm hl hu]

set_option maxHeartbeats 1500000 in
lemma map_maximal [Algebra A B] [Module.IsTorsionFree A B] :
    Ideal.map (algebraMap A B) (maximalIdeal A) = maximalIdeal B ^
      Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal B) := by
  obtain ⟨n,h⟩ := nonzero_power (Ideal.map_ne_bot_of_ne_bot
    (S := B) (IsDiscreteValuationRing.not_a_field A))
  have he : Ideal.ramificationIdx' (maximalIdeal A) (maximalIdeal B) = n := by
    apply Ideal.ramificationIdx'_spec h.le
    rw [h]
    exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field B) n).not_ge
  rwa [he]

end DVR

end NumberField.Ramification.Restriction
