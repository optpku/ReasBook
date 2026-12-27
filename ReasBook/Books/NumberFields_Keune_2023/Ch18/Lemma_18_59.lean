/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import NumberFields_Keune_2023.Ch18.Lemma_18_64
public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

/-! # Lemma 18.33 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

theorem normRelation_sum_card_eq_zero_of_relIndex_eq {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) [H.Normal] (hHcyc : IsCyclic (G ⧸ H)) (n : Subgroup G →₀ ℤ)
    (hn : IsNormRelation n) (d : ℕ) (hd : d ∣ H.index) :
    ∑ U ∈ Finset.univ.filter (fun U : Subgroup G ↦ (U ⊓ H).relIndex U = d),
      n U * (Nat.card U : ℤ) = 0 := by
  classical
  letI : IsCyclic (G ⧸ H) := hHcyc
  letI : (H.subgroupOf (⊤ : Subgroup G)).Normal :=
    ⟨fun x hx y => (inferInstance : H.Normal).conj_mem x.val hx y.val⟩
  let e : G ≃* (⊤ : Subgroup G) := (Subgroup.topEquiv (G := G)).symm
  have he : H ≤ (H.subgroupOf (⊤ : Subgroup G)).comap e.toMonoidHom := by
    intro x hx
    exact hx
  let f := QuotientGroup.map H (H.subgroupOf (⊤ : Subgroup G)) e.toMonoidHom he
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (H.subgroupOf (⊤ : Subgroup G)) y
    obtain ⟨x, rfl⟩ := e.surjective x
    exact ⟨QuotientGroup.mk' H x, rfl⟩
  have hcyc : IsCyclic ((⊤ : Subgroup G) ⧸ H.subgroupOf (⊤ : Subgroup G)) :=
    isCyclic_of_surjective f hf
  have hd' : d ∣ H.relIndex (⊤ : Subgroup G) := by
    simpa using hd
  simpa only [top_inf_eq, inf_top_eq, inf_comm] using
    (NumberField.normRelation_sum_relIndex_eq_zero (⊤ : Subgroup G) H le_top hcyc n hn d hd')

open Classical in

theorem normRelation_sum_card_eq_zero_of_le {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) [H.Normal] (hHcyc : IsCyclic (G ⧸ H)) (n : Subgroup G →₀ ℤ)
    (hn : IsNormRelation n) :
    ∑ U : Subgroup H, n (U.map H.subtype) * (Nat.card U : ℤ) = 0 := by
  classical
  have h := NumberField.normRelation_sum_card_eq_zero_of_relIndex_eq H hHcyc n hn 1 (one_dvd _)
  have hidx (U : Subgroup G) : (U ⊓ H).relIndex U = 1 ↔ U ≤ H := by
    rw [Subgroup.relIndex_eq_one]
    exact ⟨fun hU => hU.trans inf_le_right, fun hU => le_inf le_rfl hU⟩
  refine Eq.trans ?_ h
  refine Finset.sum_bij (fun U _ => U.map H.subtype) ?_ ?_ ?_ ?_
  · intro U _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hidx _).mpr ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact x.property
  · intro U _ V _ hUV
    apply SetLike.ext
    intro x
    have hm (W : Subgroup H) : (x : G) ∈ W.map H.subtype ↔ x ∈ W := by
      constructor
      · rintro ⟨y, hy, he⟩
        have hyx : y = x := Subtype.ext he
        exact hyx ▸ hy
      · intro hx
        exact ⟨x, hx, rfl⟩
    rw [← hm U, ← hm V, hUV]
  · intro V hV
    have hVH : V ≤ H := (hidx V).mp (Finset.mem_filter.mp hV).2
    refine ⟨V.subgroupOf H, Finset.mem_univ _, ?_⟩
    apply SetLike.ext
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hVH hx⟩, hx, rfl⟩
  · intro U _
    let f : U → U.map H.subtype := fun x => ⟨x.val.val, x.val, x.property, rfl⟩
    have hf : Function.Bijective f := by
      constructor
      · intro x y hxy
        exact Subtype.ext (Subtype.ext (congrArg (fun z : U.map H.subtype => (z : G)) hxy))
      · rintro ⟨z, hz⟩
        obtain ⟨x, hx, rfl⟩ := hz
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [Nat.card_congr (Equiv.ofBijective f hf)]

open Classical in

theorem normRelation_sum_card_eq_zero_of_relIndex_eq_top {G : Type u} [Group G] [Fintype G]
    (H : Subgroup G) [H.Normal] (hHcyc : IsCyclic (G ⧸ H)) (n : Subgroup G →₀ ℤ)
    (hn : IsNormRelation n) (d : ℕ) (hd : d ∣ H.index) :
    ∑ U ∈ Finset.univ.filter (fun U : Subgroup G ↦ (U ⊓ H).relIndex U = d),
      n U * (Nat.card U : ℤ) = 0 := by
  exact NumberField.normRelation_sum_card_eq_zero_of_relIndex_eq H hHcyc n hn d hd

end NumberField
