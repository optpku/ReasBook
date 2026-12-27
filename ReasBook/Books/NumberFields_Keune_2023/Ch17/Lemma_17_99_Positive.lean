/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Layers

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.NormSteps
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

variable [IsCyclic Gal(E/F)] (ℓ : ℕ) (hℓ : ℓ.Prime) (hd : Module.finrank F E = ℓ)
  (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)
include hℓ hd ht

set_option maxHeartbeats 1500000 in
lemma ramified (ht0 : 0 ≤ t) (i : ℕ) (hi : 0 < i) :
    Layer F E i (if (i:ℤ) ≤ t then (i:ℤ) else (ℓ:ℤ)*(i-t)+t)
      (if (i:ℤ) = t then ℓ else 1) := by
  have hc := (IsGalois.card_aut_eq_finrank F E).trans hd
  letI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : Fact (Nat.card Gal(E/F)).Prime := ⟨by rw [hc];exact hℓ⟩
  have he : Nat.card (ramificationFiltration F E 0) = ℓ := by
    rw [ht.2.1 0 (by omega) ht0,Subgroup.card_top,hc]
  have hf : Nat.card (ramificationFiltration F E 0) * 1 = Module.finrank F E := by
    rw [he,mul_one,hd]
  have htr (s : ℕ) : traceIdeal F E s = P[F]^(((t.toNat+1)*(ℓ-1)+s)/ℓ) := by
    rw [jump_trace F E ℓ hd t ht,if_neg (show t ≠ -1 by omega),
      show (t+1).toNat = t.toNat+1 by omega]
  have hb (s r : ℕ) (hs : 0 < s) (hr : r ≤ s) (h : traceIdeal F E s ≤ P[F]^r) :
      N[F,E] s ≤ U[F] r := norm_bound F E 1 hf s r hs (by omega) h

  by_cases hit : (i:ℤ) ≤ t
  · rw [if_pos hit]
    letI := wild_char F E ℓ hℓ hd t ht (by omega)
    obtain ⟨h,h',hmore⟩ := before_break ℓ t.toNat i hℓ.one_lt (by omega)
    have h₁ : traceIdeal F E i ≤ P[F]^i := (htr i).trans_le (Ideal.pow_le_pow_right h)
    have h₂ : traceIdeal F E (i+1) ≤ P[F]^(i+1) :=
      (htr (i+1)).trans_le (Ideal.pow_le_pow_right h')
    refine ⟨hb _ _ hi le_rfl h₁,?_,jump_bound F E ℓ hd he i hi h₁ h₂ ((i:ℤ)=t) ?_⟩
    · simpa only [Nat.cast_succ] using hb (i+1) _ (by omega) le_rfl h₂
    · intro hn
      exact (htr i).trans_le (Ideal.pow_le_pow_right (hmore (by omega)))
  · let s := t.toNat + ℓ*(i-t.toNat)
    have heq : ((ℓ:ℤ)*(i-t)+t) = s := by
      dsimp [s]
      rw [Nat.cast_sub (by omega : t.toNat ≤ i),Int.toNat_of_nonneg ht0,add_comm]
    rw [if_neg hit,if_neg (show (i:ℤ) ≠ t by omega),heq]
    obtain ⟨hs,ha,hb'⟩ := after_break ℓ t.toNat i hℓ.one_lt (by omega)
    have h₁ : traceIdeal F E s = P[F]^i := (htr s).trans (congrArg (P[F] ^ ·) ha)
    have h₂ : traceIdeal F E (s+1) ≤ P[F]^(i+1) :=
      (htr (s+1)).trans_le (Ideal.pow_le_pow_right hb')
    have hs' : i+1 ≤ s := hs
    refine ⟨hb s _ (by omega) (by omega) h₁.le,?_,
      (trace_lift F E 1 hf i s (by omega) h₁ h₂ (by omega)).le⟩
    simpa only [Nat.cast_succ] using hb (s+1) (i+1) (by omega) (by omega) h₂

end NumberField.Ramification.NormSteps
