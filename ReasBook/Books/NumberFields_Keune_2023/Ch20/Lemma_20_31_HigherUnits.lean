/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Lemma_11_41_PrincipalUnits
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.OpenSubgroup

@[expose] public section

open Filter Topology

open ValuativeRel

noncomputable section

universe u

namespace ValuationSubring

variable {K : Type u} [Field K] [TopologicalSpace K]

end ValuationSubring

namespace IsNonarchimedeanLocalField

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

abbrev valuationSubring : ValuationSubring K := (ValuativeRel.valuation K).valuationSubring

def higherUnitGroup (n : ℕ) : Subgroup Kˣ :=
  (valuationSubring K).higherPrincipalUnitGroup n

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem higherUnitGroup_def (n : ℕ) :
    higherUnitGroup K n = (valuationSubring K).higherPrincipalUnitGroup n := rfl

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem mem_higherUnitGroup_iff {n : ℕ} {x : Kˣ} :
    x ∈ higherUnitGroup K n ↔
      x ∈ (valuationSubring K).unitGroup ∧
        ∃ a ∈ IsLocalRing.maximalIdeal (valuationSubring K) ^ n, (x : K) = 1 + (a : K) :=
  ValuationSubring.mem_higherPrincipalUnitGroup_iff (valuationSubring K)

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem higherUnitGroup_antitone : Antitone (higherUnitGroup K) :=
  (valuationSubring K).higherPrincipalUnitGroup_antitone

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in

theorem higherUnitGroup_one : higherUnitGroup K 1 = (valuationSubring K).principalUnitGroup :=
  (valuationSubring K).higherPrincipalUnitGroup_one

theorem higherUnitGroup_isOpen (n : ℕ) : IsOpen (higherUnitGroup K n : Set Kˣ) :=
  by
    classical
    let O := valuationSubring K
    letI : IsDiscreteValuationRing O := inferInstanceAs (IsDiscreteValuationRing 𝒪[K])
    let I : Ideal O := IsLocalRing.maximalIdeal O ^ n
    let g := Submodule.IsPrincipal.generator I
    have hO : IsOpen (O : Set K) := (valuation K).isOpen_valuationSubring
    have hI : I ≠ ⊥ := by
      have hm : IsLocalRing.maximalIdeal O ≠ ⊥ :=
        Ring.ne_bot_of_isMaximal_of_not_isField (IsLocalRing.maximalIdeal.isMaximal _)
          (IsDiscreteValuationRing.not_isField _)
      exact pow_ne_zero _ hm
    have hg : (g : K) ≠ 0 := by
      intro h
      exact hI ((Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero I).mpr (Subtype.ext h))
    let B : Set K := (Subtype.val : O → K) '' (I : Set O)
    have hB : B = (fun x : K => (g : K)*x) '' (O : Set K) := by
      ext x
      constructor
      · rintro ⟨a,ha,rfl⟩
        obtain ⟨t,ht⟩ := (Submodule.IsPrincipal.mem_iff_eq_smul_generator I).mp ha
        exact ⟨t,t.property,by rw [ht]; change (g : K)*t = (t:K)*g; ring⟩
      · rintro ⟨x,hx,rfl⟩
        let t : O := ⟨x,hx⟩
        exact ⟨g*t,I.mul_mem_right t (Submodule.IsPrincipal.generator_mem I),rfl⟩
    have hBo : IsOpen B := hB ▸ (Homeomorph.mulLeft₀ (g : K) hg).isOpenMap _ hO
    have hU : IsOpen (O.unitGroup : Set Kˣ) := by
      have heq : (O.unitGroup : Set Kˣ) = {x : Kˣ | (x : K) ∈ O} ∩ {x : Kˣ | ((x ⁻¹ : Kˣ) : K) ∈ O} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Units.val_inv_eq_inv_val]
        change x ∈ O.unitGroup ↔ (x : K) ∈ O ∧ ((x : K)⁻¹) ∈ O
        have hx : O.valuation (x : K) ≠ 0 := by
          first
          | exact map_ne_zero _ (Units.ne_zero x)
          | intro h
            have hm := O.valuation.map_mul (x : K) ((x : K)⁻¹)
            rw [mul_inv_cancel₀ (Units.ne_zero x), map_one, h, zero_mul] at hm
            exact one_ne_zero hm
        have hp : 0 < O.valuation (x : K) := lt_of_le_of_ne zero_le hx.symm
        simp only [O.mem_unitGroup_iff, ← O.valuation_le_one_iff, Valuation.map_inv]
        rw [inv_le_one₀ hp]
        exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
      rw [heq]
      exact (hO.preimage Units.continuous_val).inter (hO.preimage (Units.continuous_val.comp continuous_inv))
    have heq : (higherUnitGroup K n : Set Kˣ) =
        (O.unitGroup : Set Kˣ) ∩ (fun x : Kˣ => (x : K)-1) ⁻¹' B := by
      ext x
      rw [SetLike.mem_coe,mem_higherUnitGroup_iff,Set.mem_inter_iff]
      refine and_congr_right fun _ => ?_
      constructor
      · rintro ⟨a,ha,he⟩
        exact ⟨a,ha,by change (a:K) = (x:K) - 1; rw [he]; ring⟩
      · rintro ⟨a,ha,he⟩
        exact ⟨a,ha,by change (a : K) = (x:K) - 1 at he; rw [he]; ring⟩
    rw [heq]
    exact hU.inter (hBo.preimage (Units.continuous_val.sub continuous_const))

theorem higherUnitGroup_hasBasis :
    (𝓝 (1 : Kˣ)).HasBasis (fun n : ℕ ↦ 1 ≤ n) (fun n ↦ (higherUnitGroup K n : Set Kˣ)) := by
  classical
  let O := valuationSubring K
  letI := IsTopologicalAddGroup.rightUniformSpace K
  letI := isUniformAddGroup_of_addCommGroup (G := K)
  letI : IsDiscreteValuationRing O := inferInstanceAs (IsDiscreteValuationRing 𝒪[K])
  letI : IsTopologicalRing O := inferInstanceAs (IsTopologicalRing 𝒪[K])
  letI : CompactSpace O := inferInstanceAs (CompactSpace 𝒪[K])
  letI : T2Space K := (inferInstance : T2Space K)
  letI : T2Space O := inferInstanceAs (T2Space 𝒪[K])
  let m := IsLocalRing.maximalIdeal O
  rw [Filter.hasBasis_iff]
  intro V
  constructor
  · intro hV
    have hW : Units.val '' V ∈ 𝓝 (1 : K) :=
      IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap.image_mem_nhds hV
    let B := (fun a : O => 1 + (a : K)) ⁻¹' (Units.val '' V)
    have hB : B ∈ 𝓝 (0 : O) := by
      apply (continuous_const.add continuous_subtype_val).continuousAt.preimage_mem_nhds
      simpa using hW
    have hC (n : ℕ) : IsCompact ((m ^ n : Ideal O) : Set O) :=
      (IsNoetherianRing.isClosed_ideal (m^n)).isCompact
    have hD : Antitone (fun n : ℕ => ((m^n : Ideal O) : Set O)) := fun _ _ hij => Ideal.pow_le_pow_right hij
    obtain ⟨n,hn⟩ := exists_subset_nhds_of_isCompact hD.directed_ge hC (U := B) (by
      intro a ha
      have hh : a ∈ ⨅ i : ℕ, m ^ i := Ideal.mem_iInf.mpr (Set.mem_iInter.mp ha)
      rw [Ideal.iInf_pow_eq_bot_of_isLocalRing m Ideal.IsPrime.ne_top'] at hh
      have ha : a = 0 := Ideal.mem_bot.mp hh
      simpa only [ha] using hB)
    refine ⟨n+1, by omega, ?_⟩
    intro x hx
    obtain ⟨_,a,ha,he⟩ := (mem_higherUnitGroup_iff K).mp hx
    obtain ⟨y,hy,he'⟩ := hn (Ideal.pow_le_pow_right (Nat.le_succ n) ha)
    exact Units.val_injective (he'.trans he.symm) ▸ hy
  · rintro ⟨n,_,hn⟩
    exact Filter.mem_of_superset ((higherUnitGroup_isOpen K n).mem_nhds (higherUnitGroup K n).one_mem) hn

theorem mem_nhds_one_iff (V : Set Kˣ) :
    V ∈ 𝓝 (1 : Kˣ) ↔ ∃ n : ℕ, 1 ≤ n ∧ (higherUnitGroup K n : Set Kˣ) ⊆ V :=
  higherUnitGroup_hasBasis K |>.mem_iff

end IsNonarchimedeanLocalField
