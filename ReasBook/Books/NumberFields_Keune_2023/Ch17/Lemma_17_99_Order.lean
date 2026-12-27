/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Integral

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

set_option maxHeartbeats 1500000 in
lemma norm_span (f : ℕ)
    (hf : Nat.card (ramificationFiltration F E 0) * f = Module.finrank F E)
    {s : ℕ} {x : O[E]} (hx : Ideal.span {x} = P[E] ^ s) :
    Ideal.span {nm F E x} = P[F]^(f*s) := by
  letI := field_dvr F
  letI := field_dvr E
  letI := integral_torsionFree F E
  let e := Nat.card (ramificationFiltration F E 0)
  have he : 0 < e := Nat.card_pos (α:=ramificationFiltration F E 0)
  have nx : x ≠ 0 := by
    intro h
    have hne : P[E]^s ≠ ⊥ := pow_ne_zero _ (IsDiscreteValuationRing.not_a_field O[E])
    apply hne
    rw [← hx,Ideal.span_singleton_eq_bot,h]
  have nn : Ideal.span {nm F E x} ≠ (⊥ : Ideal O[F]) := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    intro h
    have nz : (x:E) ≠ 0 := fun h0 => nx (Subtype.ext h0)
    exact Algebra.norm_ne_zero_iff.mpr nz (congrArg O[F].toSubring.subtype h)
  obtain ⟨k,hk⟩ := nonzero_power nn
  have hm := congrArg (Ideal.map (algebraMap O[F] O[E])) hk
  rw [Ideal.map_span,Set.image_singleton,Ideal.map_pow,map_maximal,inertia_order,
    ← pow_mul,nm_prod,← Ideal.prod_span_singleton] at hm
  have hσ (σ : Gal(E/F)) : Ideal.span {act F E σ x} = P[E]^s := by
    have h := congrArg (Ideal.map (act F E σ)) hx
    rw [Ideal.map_span,Set.image_singleton,Ideal.map_pow,map_ringEquiv_maximalIdeal] at h
    exact h
  simp_rw [hσ, Finset.prod_const,Finset.card_univ, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank,← pow_mul] at hm
  have hh : e * k = s * Module.finrank F E := exponent_eq hm.symm
  have : k = f * s := Nat.eq_of_mul_eq_mul_left he
    (hh.trans (by rw [← hf]; dsimp [e]; ring))
  rw [hk,this]

set_option maxHeartbeats 1500000 in
lemma norm_mem (f : ℕ)
    (hf : Nat.card (ramificationFiltration F E 0) * f = Module.finrank F E)
    {s : ℕ} {x : O[E]} (hx : x ∈ P[E] ^ s) : nm F E x ∈ P[F] ^ (f * s) := by
  letI := field_dvr E
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible O[E]
  have h : Ideal.span {a^s} = P[E]^s := by rw [← Ideal.span_singleton_pow,ha.maximalIdeal_eq]
  rw [← h,Ideal.mem_span_singleton] at hx
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul,← norm_span F E f hf h,Ideal.mem_span_singleton]
  exact dvd_mul_right _ _

end NumberField.Ramification.NormSteps
