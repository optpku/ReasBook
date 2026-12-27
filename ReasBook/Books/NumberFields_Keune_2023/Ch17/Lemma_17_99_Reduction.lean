/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Lifting
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Graded
public import NumberFields_Keune_2023.Ch17.Remark_17_102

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

open ResidueNorm
variable [IsCyclic Gal(E/F)] [Fact (Nat.card Gal(E/F)).Prime]

set_option maxHeartbeats 1500000 in
/-- Choose the generator of the base ideal to be the norm of a generator.
Thus the leading coefficient of the residue polynomial is one. -/
lemma reduce_index (ℓ : ℕ) [Fact ℓ.Prime] [CharP k[F] ℓ] (hd : Module.finrank F E = ℓ)
    (i : ℕ) (hi : 0 < i) (ht' : traceIdeal F E (i + 1) ≤ P[F] ^ (i + 1))
    (y : O[E]) (hy : y ∈ P[E] ^ i) (hw : Ideal.span {nm F E y} = P[F] ^ i)
    (b : O[F]) (hb : tr F E y - nm F E y * b ∈ P[F] ^ (i + 1)) :
    (U[F] ((i:ℤ)+1) ⊔ N[F,E] i).relIndex (U[F] i) ≤
    Nat.card (k[F] ⧸ (reduction k[F] ℓ 1 (residue O[F] b)).range) := by
  refine graded_bound i hi (nm F E y) hw _ le_sup_left _ ?_
  rintro a ⟨z,hz⟩ x hx he
  obtain ⟨r,rfl⟩ := residue_surjective z
  have h₀ : a - (b*r + r^ℓ) ∈ P[F] := by
    rw [← residue_eq_zero_iff,map_sub,map_add,map_mul,map_pow,sub_eq_zero]
    rw [reduction_apply,one_mul] at hz
    exact hz.symm
  have hn : nm F E y ∈ P[F]^i := by
    rw [← hw]; exact Ideal.subset_span (Set.mem_singleton _)
  have h₁ : nm F E y * (a-(b*r+r^ℓ)) ∈ P[F]^(i+1) := by
    rw [pow_succ];exact Ideal.mul_mem_mul hn h₀
  have h₂ := Ideal.mul_mem_left _ r hb
  refine norm_coset F E hi ht' x hx (nm F E y * a) he
    (Ideal.mul_mem_left _ (algebraMap O[F] O[E] r) hy) ?_
  rw [tr_scale,nm_scale,hd]
  convert sub_mem h₁ h₂ using 1
  ring

set_option maxHeartbeats 1500000 in
lemma jump_bound (ℓ : ℕ) [Fact ℓ.Prime] [CharP k[F] ℓ] (hd : Module.finrank F E = ℓ)
    (he : Nat.card (ramificationFiltration F E 0) = ℓ) (i : ℕ) (hi : 0 < i)
    (ht : traceIdeal F E i ≤ P[F] ^ i) (ht' : traceIdeal F E (i + 1) ≤ P[F] ^ (i + 1))
    (c : Prop) [Decidable c] (hmore : ¬c → traceIdeal F E i ≤ P[F] ^ (i + 1)) :
    (U[F] ((i:ℤ)+1) ⊔ N[F,E] i).relIndex (U[F] i) ≤ if c then ℓ else 1 := by
  letI := field_dvr E
  letI : Finite k[F] := inferInstanceAs (Finite (ResidueField (v₀ F).integer))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible O[E]
  let y := π ^ i
  have hy : Ideal.span {y} = P[E]^i := by
    rw [hπ.maximalIdeal_eq,Ideal.span_singleton_pow]
  have hm : y ∈ P[E]^i := by rw [← hy];exact Ideal.subset_span (Set.mem_singleton _)
  have hw := norm_span F E 1 (by rw [he,hd,mul_one]) hy
  rw [one_mul] at hw
  split
  · have htr := ht (trace_mem F E hm)
    rw [← hw,Ideal.mem_span_singleton] at htr
    obtain ⟨b,hb⟩ := htr
    refine (reduce_index F E ℓ hd i hi ht' y hm hw b (by rw [hb,sub_self];exact Ideal.zero_mem _)).trans ?_
    exact coker_card_le ℓ _ _ one_ne_zero
  · next hc =>
    have hh : tr F E y - nm F E y * 0 ∈ P[F]^(i+1) := by
      rw [mul_zero,sub_zero];exact hmore hc (trace_mem F E hm)
    refine (reduce_index F E ℓ hd i hi ht' y hm hw 0 hh).trans ?_
    rw [map_zero,coker_card_eq_ker_card]
    have hk : (reduction k[F] ℓ 1 0).ker = ⊥ := by
      ext z
      rw [mem_ker_iff,zero_mul,zero_add,one_mul,AddSubgroup.mem_bot]
      exact pow_eq_zero_iff (Fact.out : Nat.Prime ℓ).ne_zero
    rw [hk,AddSubgroup.card_bot]

end NumberField.Ramification.NormSteps
