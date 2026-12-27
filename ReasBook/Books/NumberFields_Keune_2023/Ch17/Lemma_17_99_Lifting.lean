/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Low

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

variable [IsCyclic Gal(E/F)] [Fact (Nat.card Gal(E/F)).Prime]

set_option maxHeartbeats 1500000 in
lemma norm_coset {i s : ℕ} (hs : 0 < s) (ht : traceIdeal F E (s + 1) ≤ P[F] ^ (i + 1))
    (x : Fˣ) (hx : x ∈ O[F].unitGroup) (a : O[F]) (he : (x : F) = 1 + (a : F))
    {y : O[E]} (hy : y ∈ P[E] ^ s) (ha : a - (tr F E y + nm F E y) ∈ P[F] ^ (i + 1)) :
    x ∈ U[F] ((i:ℤ)+1) ⊔ N[F,E] s := by
  have h := ht (trace_mono F E (show s+1 ≤ 2*s by omega) (error_mem F E hs hy))
  have hx' : (1+a) - nm F E (1+y) ∈ P[F]^(i+1) := by
    convert sub_mem ha h using 1
    ring
  have hu := principal_isUnit hs hy
  let u := liftUnit (nm F E (1+y)) (hu.map (nm F E))
  have hmem : u ∈ N[F,E] s := unit_norm_mem F E (1+y) hu s (principal_mem hs hy)
  have hv : x/u ∈ U[F] ((i:ℤ)+1) := by
    rw [← Nat.cast_succ]
    exact unit_difference (i+1) x u hx (lift_mem _ _) (a:=1+a) (b:=nm F E (1+y)) he.symm rfl hx'
  exact Subgroup.mem_sup.mpr ⟨_,hv,_,hmem,div_mul_cancel _ _⟩

set_option maxHeartbeats 1500000 in
lemma trace_lift (f : ℕ)
    (hf : Nat.card (ramificationFiltration F E 0) * f = Module.finrank F E)
    (i s : ℕ) (hs : 0 < s) (ht : traceIdeal F E s = P[F] ^ i)
    (ht' : traceIdeal F E (s + 1) ≤ P[F] ^ (i + 1)) (hn : i + 1 ≤ f * s) :
    (U[F] ((i:ℤ)+1) ⊔ N[F,E] s).relIndex (U[F] i) = 1 := by
  apply Subgroup.relIndex_eq_one.mpr
  intro x hx
  obtain ⟨hu,a,ha,he⟩ := (mem_level _ _).mp hx
  rw [← ht] at ha
  obtain ⟨y,hy,ey⟩ := trace_preimage F E ha
  refine norm_coset F E hs ht' x hu a he hy ?_
  rw [show tr F E y = a from Subtype.ext ey,sub_add_cancel_left]
  exact neg_mem (Ideal.pow_le_pow_right hn (norm_mem F E f hf hy))

end NumberField.Ramification.NormSteps
