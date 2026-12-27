/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Convex
public import NumberFields_Keune_2023.Ch20.Lemma_20_31_HigherUnits
public import NumberFields_Keune_2023.Ch15.Definition_15_71
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Lemma 20.20 · Keune, *Number Fields* -/

@[expose] public section

open Filter Topology

open ValuativeRel

noncomputable section

universe u

namespace IsNonarchimedeanLocalField

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

theorem isOpen_iff_exists_higherUnitGroup_le (H : Subgroup Kˣ) :
    IsOpen (H : Set Kˣ) ↔ ∃ n : ℕ, 1 ≤ n ∧ higherUnitGroup K n ≤ H := by
  constructor
  · intro hH
    exact (mem_nhds_one_iff K (H : Set Kˣ)).mp (hH.mem_nhds H.one_mem)
  · rintro ⟨n, _, hn⟩
    rw [isOpen_iff_mem_nhds]
    intro a ha
    let U : Set Kˣ := (fun b : Kˣ => a⁻¹ * b) ⁻¹' (higherUnitGroup K n : Set Kˣ)
    have hc : Continuous (fun b : Kˣ => a⁻¹ * b) := continuous_const.mul continuous_id
    have hU : IsOpen U := (higherUnitGroup_isOpen K n).preimage hc
    have haU : a ∈ U := by
      change a⁻¹ * a ∈ higherUnitGroup K n
      simpa only [inv_mul_cancel] using (higherUnitGroup K n).one_mem
    refine Filter.mem_of_superset (hU.mem_nhds haU) ?_
    intro b hb
    change a⁻¹ * b ∈ higherUnitGroup K n at hb
    have hm : a * (a⁻¹ * b) ∈ H := H.mul_mem ha (hn hb)
    change b ∈ H
    simpa only [← mul_assoc, mul_inv_cancel, one_mul] using hm

theorem isOpen_of_exists_higherUnitGroup_le {H : Subgroup Kˣ}
    (h_exists : ∃ n : ℕ, 1 ≤ n ∧ higherUnitGroup K n ≤ H) : IsOpen (H : Set Kˣ) := by
  exact (isOpen_iff_exists_higherUnitGroup_le K H).mpr h_exists

theorem exists_higherUnitGroup_le_of_isOpen {H : Subgroup Kˣ}
    (hH : IsOpen (H : Set Kˣ)) : ∃ n : ℕ, 1 ≤ n ∧ higherUnitGroup K n ≤ H := by
  exact (isOpen_iff_exists_higherUnitGroup_le K H).mp hH

end IsNonarchimedeanLocalField

namespace NumberField

/-- At a real infinite place an open subgroup contains the positive units.
At a complex place the entire unit group is required. -/
theorem isOpen_infiniteCompletionUnitSubgroup_iff {K : Type u} [Field K] [NumberField K]
    (v : InfinitePlace K) (H : Subgroup v.Completionˣ) :
    IsOpen (H : Set v.Completionˣ) ↔ Modulus.infiniteRayUnits v ≤ H := by
  classical
  constructor
  · intro hopen
    have hclosed : IsClosed (H : Set v.Completionˣ) :=
      Subgroup.isClosed_of_isOpen H hopen
    have hcl : IsClopen (H : Set v.Completionˣ) := by
      constructor <;> assumption
    have htransport {L : Type} [Field L] [TopologicalSpace L]
        (e : v.Completion ≃+* L) (he : Continuous (fun z : L => e.symm z))
        {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
        (g : X → L) (hg : Continuous g) (hg0 : ∀ y, g y ≠ 0)
        (hg1 : (1 : L) ∈ Set.range g)
        (x : v.Completionˣ) (hx : e (x : v.Completion) ∈ Set.range g) :
        x ∈ H := by
      let u := unitsHomeomorphNeZero (G₀ := v.Completion)
      have hn (y : X) : e.symm (g y) ≠ 0 := by
        intro hzero
        have hh := congrArg e hzero
        rw [e.apply_symm_apply, map_zero] at hh
        exact hg0 y hh
      let k : X → {z : v.Completion // z ≠ 0} :=
        fun y => ⟨e.symm (g y), hn y⟩
      let f : X → v.Completionˣ := fun y => u.symm (k y)
      have hk : Continuous k := (he.comp hg).subtype_mk hn
      have hf : Continuous f := u.symm.continuous.comp hk
      have hmem (a : v.Completionˣ)
          (ha : e (a : v.Completion) ∈ Set.range g) : a ∈ Set.range f := by
        obtain ⟨y, hy⟩ := ha
        refine ⟨y, ?_⟩
        apply u.injective
        change u (u.symm (k y)) = u a
        rw [u.apply_symm_apply]
        apply Subtype.ext
        change e.symm (g y) = (a : v.Completion)
        rw [hy, e.symm_apply_apply]
      have h1 : (1 : v.Completionˣ) ∈ Set.range f := by
        apply hmem
        change e 1 ∈ Set.range g
        rw [map_one]
        exact hg1
      have hsub : Set.range f ⊆ (H : Set v.Completionˣ) :=
        (isPreconnected_range hf).subset_isClopen hcl ⟨1, h1, H.one_mem⟩
      exact hsub (hmem x hx)
    intro x hx
    change ∀ hv : v.IsReal, 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (x : v.Completion) at hx
    by_cases hv : v.IsReal
    · let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv
      have he : Continuous (fun t : ℝ => e.symm t) :=
        (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv).symm.isometry.continuous
      letI : PreconnectedSpace (Set.Ioi (0 : ℝ)) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
      have hx' : 0 < e (x : v.Completion) := hx hv
      exact htransport e he (fun t : Set.Ioi (0 : ℝ) => (t : ℝ))
        continuous_subtype_val (fun t => ne_of_gt t.property)
        ⟨⟨1, Set.mem_Ioi.mpr (show (0 : ℝ) < 1 from zero_lt_one)⟩, rfl⟩ x ⟨⟨e (x : v.Completion), hx'⟩, rfl⟩
    · have hv' : v.IsComplex := by
        exact NumberField.InfinitePlace.not_isReal_iff_isComplex.mp hv
      let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv'
      have he : Continuous (fun z : ℂ => e.symm z) :=
        (NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv').symm.isometry.continuous
      have hg : Continuous (fun z : ℂˣ => (z : ℂ)) :=
        continuous_subtype_val.comp (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
      have hne : e (x : v.Completion) ≠ 0 := by
        intro hz
        exact x.ne_zero (e.injective (hz.trans (map_zero e).symm))
      exact htransport e he (fun z : ℂˣ => (z : ℂ)) hg
        (fun z => z.ne_zero) ⟨1, rfl⟩ x ⟨Units.mk0 _ hne, rfl⟩
  · intro h
    suffices (H : Set v.Completionˣ) ∈ nhds (1 : v.Completionˣ) from
      Subgroup.isOpen_of_mem_nhds H this
    by_cases hv : v.IsReal
    · let f : v.Completionˣ → ℝ := fun x =>
        NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (x : v.Completion)
      have hval : Continuous (fun x : v.Completionˣ => (x : v.Completion)) :=
        continuous_subtype_val.comp (unitsHomeomorphNeZero (G₀ := v.Completion)).continuous
      have hf : Continuous f :=
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv).continuous.comp hval
      have h1 : (1 : v.Completionˣ) ∈ f ⁻¹' Set.Ioi (0 : ℝ) := by
        change 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv (1 : v.Completion)
        rw [map_one]
        exact zero_lt_one
      refine Filter.mem_of_superset ((isOpen_Ioi.preimage hf).mem_nhds h1) ?_
      intro x hx
      apply h
      change ∀ hw : v.IsReal, 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (x : v.Completion)
      intro hw
      exact hx
    · refine Filter.mem_of_superset Filter.univ_mem ?_
      intro x _
      apply h
      change ∀ hw : v.IsReal, 0 < NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hw (x : v.Completion)
      intro hw
      exact (hv hw).elim

end NumberField
