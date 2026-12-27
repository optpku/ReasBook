/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Composition
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Prime
public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Identity

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]
open NormSteps
local notation "V[" A "," B "]" => ramificationFiltration A B
local notation "φ[" A "," B "]" => herbrandPhi A B
local notation "𝓝[" A "," B "]" => Units.map (Algebra.norm A : B →* A)

open IntermediateField Module
open _root_.LocalField.NFArtin

set_option maxHeartbeats 1500000 in
lemma smaller (F E : Type u) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    (H : Subgroup Gal(E/F)) (hb : H ≠ ⊥) (ht : H ≠ ⊤) :
    finrank F (fixedField H) < finrank F E ∧ finrank (fixedField H) E < finrank F E := by
  have h₁ : 1 < finrank (fixedField H) E := by
    rw [finrank_fixedField_eq_card]
    exact H.one_lt_card_iff_ne_bot.mpr hb
  have h₂ := Nat.mul_lt_mul_of_pos_left h₁ (show 0 < finrank F (fixedField H) from finrank_pos)
  rw [mul_one,finrank_mul_finrank] at h₂
  refine ⟨h₂,?_⟩
  rw [finrank_fixedField_eq_card,← IsGalois.card_aut_eq_finrank F E]
  exact lt_of_le_of_ne (Subgroup.card_le_card_group H) (fun h => ht (H.eq_top_of_card_eq h))

set_option maxHeartbeats 1500000 in
lemma by_degree (n : ℕ) :
    ∀ (F E : Type u) [Field F] [Field E] [Algebra F E]
      [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [FiniteDimensional F E] [IsGalois F E], finrank F E = n →
      ∀ i : ℤ, -1 ≤ i → ∃ s : ℤ, Estimate F E i s := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F E _ _ _ _ _ _ _ _ _ _ _ hn i hi
    letI : (v₀ F).HasExtension (v₀ E) := automatic
    by_cases h₁ : finrank F E = 1
    · exact ⟨i,degree_one F E h₁ i hi⟩
    by_cases hp : (finrank F E).Prime
    · exact prime_case F E hp i hi
    have hc := IsGalois.card_aut_eq_finrank F E
    have hd : 1 < finrank F E := by have := (finrank_pos : 0 < finrank F E);omega
    letI := local_solvable F E
    obtain ⟨H,hN,hb,ht⟩ := normal_step (G:=Gal(E/F)) (by rwa [hc]) (by rwa [hc])
    let K := fixedField H
    obtain ⟨v,t,hK,hF⟩ := _root_.LocalField.NFArtin.extend F K
    letI : (v₀ K).HasExtension (v₀ E) := automatic
    obtain ⟨h₁',h₂'⟩ := smaller F E H hb ht
    obtain ⟨j,hj⟩ := ih _ (h₁'.trans_eq hn) F K rfl i hi
    obtain ⟨s,hs⟩ := ih _ (h₂'.trans_eq hn) K E rfl j hj.1
    exact ⟨s,combine F E H i j s hj hs⟩

end NumberField.Ramification.NormTower
