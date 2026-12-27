/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Lemma_17_107_Estimate
public import NumberFields_Keune_2023.Ch17.Lemma_17_99_Low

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

lemma trivial_order (hd : Module.finrank F E = 1) (i : ℤ) :
    Nat.card (V[F,E] i) = 1 := by
  have h := Subgroup.card_le_card_group (V[F,E] i)
  rw [IsGalois.card_aut_eq_finrank,hd] at h
  exact le_antisymm h (Nat.card_pos (α:=V[F,E] i))

set_option maxHeartbeats 1500000 in
lemma one_norm (hd : Module.finrank F E = 1) (i : ℤ) (hi : -1 ≤ i) :
    N[F,E] i = U[F] i := by
  have he := trivial_order F E hd 0
  have hf : Nat.card (V[F,E] 0) * 1 = Module.finrank F E := by rw [he,hd,mul_one]
  by_cases hn : i = -1
  · rw [hn,norm_all,unitFiltration_neg_one]
    refine top_unique fun x _ => ⟨Units.map (algebraMap F E : F →* E) x,Units.ext ?_⟩
    change Algebra.norm F (algebraMap F E (x:F)) = (x:F)
    rw [Algebra.norm_algebraMap,hd,pow_one]
  by_cases h0 : i = 0
  · rw [h0]
    exact le_antisymm ((norm_zero F E).trans_le inf_le_right) (zero_of_unramified F E he)
  lift i to ℕ using (show 0 ≤ i by omega)
  have hi' : 0 < i := by omega
  apply le_antisymm
  · apply unit_norm_subset F E i i
    intro x hx
    have hnm : nm F E (1+x) - 1 = nm F E x := by
      apply Subtype.ext
      change Algebra.norm F (1+(x:E)) - 1 = Algebra.norm F (x:E)
      obtain ⟨a,ha⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).2 (x:E)
      rw [← ha, ← map_one (algebraMap F E),← map_add,
        Algebra.norm_algebraMap,Algebra.norm_algebraMap,hd,pow_one,pow_one,add_sub_cancel_left]
    rw [hnm]
    simpa only [one_mul] using norm_mem F E 1 hf hx
  · intro x hx
    obtain ⟨_,a,ha,hx'⟩ := (mem_level _ x).mp hx
    letI := field_dvr F
    letI := field_dvr E
    letI := integral_torsionFree F E
    let y := algebraMap O[F] O[E] a
    have hy : y ∈ P[E]^i := by
      have h := Ideal.mem_map_of_mem (algebraMap O[F] O[E]) ha
      rw [Ideal.map_pow,map_maximal,inertia_order,he,pow_one] at h
      exact h
    refine mem_normUnitFiltration_iff.mpr
      ⟨_,principal_mem hi' hy,?_⟩
    change Algebra.norm F (1+algebraMap F E (a:F)) = (x:F)
    rw [← map_one (algebraMap F E),← map_add,Algebra.norm_algebraMap,hd,pow_one,hx']

set_option maxHeartbeats 1500000 in
lemma degree_one (hd : Module.finrank F E = 1) (i : ℤ) (hi : -1 ≤ i) :
    Estimate F E i i := by
  refine ⟨hi,?_,(one_norm F E hd i hi).le,(one_norm F E hd (i+1) (by omega)).le,?_⟩
  · by_cases hn : i = -1
    · rw [hn,Int.cast_neg,Int.cast_one,herbrandPhi_neg_one]
    lift i to ℕ using (show 0 ≤ i by omega)
    rw [Int.cast_natCast,herbrandPhi_natCast]
    simp only [trivial_order F E hd]
    simp [Nat.card_Icc]
  · rw [one_norm F E hd i hi,Subgroup.relIndex_eq_one.mpr le_sup_right,
      trivial_order F E hd,trivial_order F E hd,Nat.cast_one,div_one]

end NumberField.Ramification.NormTower
