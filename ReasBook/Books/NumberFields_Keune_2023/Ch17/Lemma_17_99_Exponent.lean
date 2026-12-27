/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_TraceIdeal
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Break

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

set_option maxHeartbeats 1500000 in
lemma jump_trace (ℓ : ℕ) (hd : Module.finrank F E = ℓ)
    (t : ℤ) (ht : IsChainJump (ramificationFiltration F E) t) (s : ℕ) :
    traceIdeal F E s =
      P[F] ^ (((t+1).toNat * (ℓ-1) + s) / (if t = -1 then 1 else ℓ)) := by
  letI := field_dvr E
  have hcard := (IsGalois.card_aut_eq_finrank F E).trans hd
  rw [trace_power F E s,local_different_exponent_eq_ramification_sum F E,
    tsum_eq_sum (s:=Finset.range (t+1).toNat) (fun j hj => by
      rw [Finset.mem_range] at hj
      rw [ht.2.2 _ (by omega),Subgroup.card_bot,Nat.sub_self])]
  have hc : (∑ j ∈ Finset.range (t+1).toNat, (Nat.card (ramificationFiltration F E (j:ℤ))-1)) =
      (t+1).toNat * (ℓ-1) := by
    rw [Finset.sum_congr rfl (g:=fun _ : ℕ => ℓ - 1) (fun j hj => by
      rw [Finset.mem_range] at hj
      rw [ht.2.1 _ (by omega) (by omega),Subgroup.card_top,hcard])]
    simp
  rw [hc]
  have hmin := ht.1
  split
  · rw [ht.2.2 0 (by omega),Subgroup.card_bot]
  · rw [ht.2.1 0 (by omega) (by omega),Subgroup.card_top,hcard]

set_option maxHeartbeats 1500000 in
lemma trace_preimage {s : ℕ} {a : O[F]} (h : a ∈ traceIdeal F E s) :
    ∃ x ∈ P[E]^s, Algebra.trace F E (x:E) = (a:F) := by
  unfold traceIdeal at h
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero => exact ⟨0,Ideal.zero_mem _,map_zero _⟩
  | add a b _ _ ha hb =>
    obtain ⟨x,hx,ex⟩ := ha
    obtain ⟨y,hy,ey⟩ := hb
    refine ⟨x+y,Ideal.add_mem _ hx hy,?_⟩
    change Algebra.trace F E ((x:E)+(y:E)) = (a:F)+(b:F)
    rw [map_add,ex,ey]
  | smul r a _ ha =>
    obtain ⟨x,hx,ex⟩ := ha
    refine ⟨algebraMap O[F] O[E] r * x,Ideal.mul_mem_left _ _ hx,?_⟩
    change Algebra.trace F E (algebraMap F E (r:F) * (x:E)) = (r:F) * (a:F)
    rw [← Algebra.smul_def,map_smul,ex,smul_eq_mul]

lemma trace_mono {i j : ℕ} (h : i ≤ j) : traceIdeal F E j ≤ traceIdeal F E i := by
  intro a ha
  obtain ⟨x,hx,ex⟩ := trace_preimage F E ha
  exact Ideal.subset_span ⟨x,Ideal.pow_le_pow_right h hx,ex⟩

end NumberField.Ramification.NormSteps
