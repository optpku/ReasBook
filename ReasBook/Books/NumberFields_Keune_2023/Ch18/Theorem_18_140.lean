/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import NumberFields_Keune_2023.Ch18.Definition_18_136

/-! # Theorem 18.71 · Keune, *Number Fields* -/

@[expose] public section

universe u v

namespace NumberField

theorem exceptional_of_isExceptionalCollection {ι : Type v} [Fintype ι] {G : Type u}
    [Group G] [Fintype G] {Gs : ι → Subgroup G} (h : IsExceptionalCollection Gs) :
    Exceptional G := by
  classical
  have hcover (g : G) : ∃ i, g ∈ Gs i := by
    have hg : g ∈ ⋃ i, (Gs i : Set G) := by
      rw [← h.cover]
      exact Set.mem_univ g
    exact Set.mem_iUnion.mp hg
  have hex (t : Finset ι) (ht : t.Nonempty) :
      trivialNormCoeff ↥(t.inf' ht Gs) = 0 := by
    change Exceptional ↥(t.inf' ht Gs)
    rw [Finset.inf'_eq_inf]
    exact h.isExceptional_inf t ht
  let C (H : Subgroup G) : Finset (Subgroup G) :=
    Finset.univ.filter (fun K : Subgroup G => IsCyclic ↥K ∧ K ≤ H)
  have hsum {R : Type} [AddCommMonoid R] (f : ℕ → R) (H : Subgroup G) :
      (∑ K ∈ C H, f (Nat.card ↥K)) =
        ∑ K ∈ Finset.univ.filter (fun K : Subgroup H => IsCyclic ↥K),
          f (Nat.card ↥K) := by
    let e := Subgroup.MapSubtype.orderIso H
    let E (K : Subgroup H) : ↥K ≃* ↥((e K).1) :=
      Subgroup.equivMapOfInjective K H.subtype (by
        intro a b hab
        exact Subtype.ext hab)
    have hcy (K : Subgroup H) : IsCyclic ↥K ↔ IsCyclic ↥((e K).1) := by
      exact (E K).isCyclic
    symm
    refine Finset.sum_bij (fun K _ => (e K).1) ?_ ?_ ?_ ?_
    · intro K hK
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcy K).mp (Finset.mem_filter.mp hK).2, (e K).2⟩
    · intro K _ L _ hKL
      exact e.injective (Subtype.ext hKL)
    · intro J hJ
      obtain ⟨_, hc, hl⟩ := Finset.mem_filter.mp hJ
      obtain ⟨K, he⟩ := e.surjective ⟨J, hl⟩
      have he' : (e K).1 = J := congrArg Subtype.val he
      refine ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcy K).mpr ?_⟩, he'⟩
      rw [he']
      exact hc
    · intro K _
      exact congrArg f (Nat.card_congr (E K).toEquiv)
  have hu : Finset.univ.biUnion (fun i => C (Gs i)) =
      Finset.univ.filter (fun K : Subgroup G => IsCyclic ↥K) := by
    apply Finset.ext
    intro K
    simp only [Finset.mem_biUnion, C, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hc, _⟩
      exact hc
    · intro hc
      have hc' := hc
      obtain ⟨⟨g, hg⟩⟩ := hc'
      obtain ⟨i, hi⟩ := hcover (g : G)
      refine ⟨i, hc, ?_⟩
      intro x hx
      obtain ⟨n, hn⟩ := hg (⟨x, hx⟩ : K)
      have hn' : g ^ n = (⟨x, hx⟩ : K) := hn
      change K.subtype (⟨x, hx⟩ : K) ∈ Gs i
      rw [← hn', map_zpow]
      exact (Gs i).zpow_mem hi n
  have hcap (t : Finset ι) (ht : t.Nonempty) :
      t.inf' ht (fun i => C (Gs i)) = C (t.inf' ht Gs) := by
    apply Finset.ext
    intro K
    have hsingle (s : Finset (Subgroup G)) :
        ({K} : Finset (Subgroup G)) ≤ s ↔ K ∈ s :=
      Finset.singleton_subset_iff
    rw [← hsingle, Finset.le_inf'_iff]
    simp only [hsingle, C, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.le_inf'_iff]
    constructor
    · intro hK
      obtain ⟨i, hi⟩ := ht
      exact ⟨(hK i hi).1, fun j hj => (hK j hj).2⟩
    · rintro ⟨hc, hl⟩ i hi
      exact ⟨hc, hl i hi⟩
  change trivialNormCoeff G = 0
  rw [trivialNormCoeff_def, ← hu, Finset.inclusion_exclusion_sum_biUnion]
  apply Finset.sum_eq_zero
  intro t ht
  rw [hcap, hsum, ← trivialNormCoeff_def, hex]
  simp

end NumberField

end

/- The hypothesis owner is `IsExceptionalCollection` (`Ch18.Definition_18_136`) and the
conclusion owner is `NumberField.Exceptional`, with unfolding `NumberField.exceptional_iff`. -/
