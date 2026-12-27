/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Reduction
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Ranges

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

def Layer (i s : ℤ) (b : ℕ) : Prop :=
  N[F,E] s ≤ U[F] i ∧ N[F,E] (s+1) ≤ U[F] (i+1) ∧
  (U[F] (i+1) ⊔ N[F,E] s).relIndex (U[F] i) ≤ b

variable [IsCyclic Gal(E/F)] (ℓ : ℕ) (hℓ : ℓ.Prime) (hd : Module.finrank F E = ℓ)
  (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t)
include hℓ hd ht

set_option maxHeartbeats 1500000 in
lemma boundary (i : ℤ) (hi : -1 ≤ i) (hi' : i ≤ 0) :
    Layer F E i i (if i = t then ℓ else 1) := by
  have hc := (IsGalois.card_aut_eq_finrank F E).trans hd
  letI : Fact (Nat.card Gal(E/F)).Prime := ⟨hc.symm ▸ hℓ⟩
  have hmin := ht.1
  have hz : N[F,E] 0 ≤ U[F] 0 := by rw [norm_zero];exact inf_le_right
  have hidx := boundary_index F E
  rw [hd] at hidx
  rcases (show i = -1 ∨ i = 0 by omega) with rfl|rfl
  · unfold Layer
    rw [neg_add_cancel, unitFiltration_neg_one]
    refine ⟨le_top,hz,?_⟩
    split
    · exact hidx.1
    · have he : Nat.card (ramificationFiltration F E 0) = Module.finrank F E := by
        rw [ht.2.1 _ (by omega) (by omega),Subgroup.card_top,IsGalois.card_aut_eq_finrank]
      rw [top_of_total F E he,Subgroup.relIndex_self]
  · unfold Layer
    rw [zero_add]
    refine ⟨hz,?_,?_⟩
    · have hp : 0 < Module.finrank k[F] k[E] := by
        have hm := ef F E
        rw [hd] at hm
        apply Nat.pos_of_ne_zero
        intro h
        rw [h,mul_zero] at hm
        exact hℓ.ne_zero hm.symm
      refine norm_bound F E _ (ef F E) 1 1 (by decide) (by omega) ?_
      rw [jump_trace F E ℓ hd t ht 1]
      apply Ideal.pow_le_pow_right
      split
      · simp
      · rw [Nat.le_div_iff_mul_le hℓ.pos, one_mul]
        have := Nat.mul_le_mul_right (ℓ-1) (show 1 ≤ (t+1).toNat by omega)
        rw [one_mul] at this
        omega
    · split
      · exact hidx.2
      · refine le_of_eq (Subgroup.relIndex_eq_one.mpr ?_)
        by_cases hneg : t = -1
        · have he : Nat.card (ramificationFiltration F E 0) = 1 := by
            rw [ht.2.2 0 (by omega),Subgroup.card_bot]
          exact (zero_of_unramified F E he).trans le_sup_right
        · exact wild_zero F E ℓ hℓ hd t ht (by omega)

set_option maxHeartbeats 1500000 in
lemma positive_unramified (ht' : t = -1) (i : ℕ) (hi : 0 < i) :
    Layer F E i i 1 := by
  subst t
  have hc := (IsGalois.card_aut_eq_finrank F E).trans hd
  letI : Fact (Nat.card Gal(E/F)).Prime := ⟨hc.symm ▸ hℓ⟩
  have hf : Nat.card (ramificationFiltration F E 0) * ℓ = Module.finrank F E := by
    rw [ht.2.2 0 (by omega),Subgroup.card_bot,one_mul,hd]
  have ht₁ (s : ℕ) : traceIdeal F E s = P[F]^s := by
    rw [jump_trace F E ℓ hd (-1) ht];simp
  have h₁ := Nat.mul_le_mul_right i hℓ.two_le
  have h₂ := Nat.mul_le_mul_right (i+1) hℓ.two_le
  refine ⟨norm_bound F E ℓ hf i i hi (by omega) (ht₁ i).le,?_,
    (trace_lift F E ℓ hf i i hi (ht₁ i) (ht₁ (i+1)).le (by omega)).le⟩
  simpa only [Nat.cast_succ] using norm_bound F E ℓ hf (i+1) (i+1)
    (by omega) (by omega) (ht₁ (i+1)).le

end NumberField.Ramification.NormSteps
