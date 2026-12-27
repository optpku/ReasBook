/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Estimate
public import NumberFields_Keune_2023.Ch17.Lemma_17_99
public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Cut

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormTower
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]
open Restriction
local notation "U[" K "]" => unitFiltration O[K]
local notation "N[" A "," B "]" => normUnitFiltration A B O[B]
local notation "k[" K "]" => ResidueField O[K]
open NormSteps
local notation "V[" A "," B "]" => ramificationFiltration A B
local notation "φ[" A "," B "]" => herbrandPhi A B
local notation "𝓝[" A "," B "]" => Units.map (Algebra.norm A : B →* A)

set_option maxHeartbeats 1500000 in
lemma prime_jump (hp : (Nat.card Gal(E/F)).Prime) :
    ∃ t, IsChainJump (V[F,E]) t := by
  letI : Fact (Nat.card Gal(E/F)).Prime := ⟨hp⟩
  letI : Nontrivial Gal(E/F) := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  obtain ⟨σ,hσ⟩ := exists_ne (1:Gal(E/F))
  let j := ramificationIndex (V[F,E]) σ
  have hcut := index_cut F E σ hσ
  have ht : V[F,E] ((j:ℤ)-1) = ⊤ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_left (fun h =>
      hσ (Subgroup.mem_bot.mp (h ▸ (show σ ∈ V[F,E] ((j:ℤ)-1) from hcut.1))))
  have hb : V[F,E] (j:ℤ) = ⊥ :=
    (Subgroup.eq_bot_or_eq_top_of_prime_card _).resolve_right (fun h => hcut.2 (by
      change σ ∈ V[F,E] (j:ℤ);rw [h];trivial))
  refine ⟨(j:ℤ)-1,by omega,fun r _ hr => top_unique ?_,fun r hr => bot_unique ?_⟩
  · exact ht ▸ (ramificationFiltration_antitone F E hr)
  · exact (ramificationFiltration_antitone F E (show (j:ℤ) ≤ r by omega)).trans hb.le

lemma inverse_lower (i s : ℤ) (hi : -1 ≤ i) (he : φ[F,E] (s : ℝ) = (i : ℝ)) : -1 ≤ s := by
  have hh : ((-1:ℤ):ℝ) ≤ (s:ℝ) := (herbrandPhi_strictMono F E).le_iff_le.mp (by
    rw [Int.cast_neg,Int.cast_one,herbrandPhi_neg_one,he];exact_mod_cast hi)
  exact_mod_cast hh

set_option maxHeartbeats 1500000 in
lemma prime_case (hp : (Module.finrank F E).Prime) (i : ℤ) (hi : -1 ≤ i) :
    ∃ s, Estimate F E i s := by
  letI : Fact (Module.finrank F E).Prime := ⟨hp⟩
  have hc := IsGalois.card_aut_eq_finrank F E
  letI : IsCyclic Gal(E/F) := isCyclic_of_prime_card hc
  obtain ⟨t,ht⟩ := prime_jump F E (by rwa [hc])
  let s := inverseHerbrandInt F E i
  have he : φ[F,E] (s:ℝ) = (i:ℝ) := by
    dsimp only [s]
    rw [inverseHerbrandInt_cast_of_cyclic_prime F E _ hp rfl t ht i hi]
    exact herbrandPhiHomeomorph_symm_apply F E _
  have h := unit_norm_indices_cyclic_prime F E _ hp rfl t ht i hi
  refine ⟨s,inverse_lower F E i s hi he,he,h.1,h.2.1,?_⟩
  have ha := h.2.2.1
  rw [inverseHerbrandDerivativeRatio_eq_psiRatio F E _ hp rfl t ht i hi] at ha
  exact ha

end NumberField.Ramification.NormTower
