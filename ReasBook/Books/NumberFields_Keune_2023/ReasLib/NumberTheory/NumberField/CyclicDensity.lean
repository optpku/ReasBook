/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Tactic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import NumberFields_Keune_2023.Ch8.Proposition_8_80

@[expose] public noncomputable section

namespace NumberField.CyclicCount

open Finset Subgroup

variable {G : Type*} [Group G] [Finite G]

set_option maxHeartbeats 1600000 in
lemma cyclic_fiber (H : Subgroup G) [IsCyclic H] :
    Nat.card {g : G // Subgroup.zpowers g = H} = Nat.totient (Nat.card H) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  have hgen (h : H) :
      Subgroup.zpowers (h : G) = H ↔ orderOf h = Nat.card H := by
    have hord : orderOf (h : G) = orderOf h :=
      orderOf_injective H.subtype Subtype.coe_injective h
    constructor
    · intro heq
      rw [← hord, ← Nat.card_zpowers, heq]
    · intro heq
      apply Subgroup.eq_of_le_of_card_ge
      · exact Subgroup.zpowers_le.mpr h.property
      · rw [Nat.card_zpowers, hord, heq]
  let e : {g : G // Subgroup.zpowers g = H} ≃
      {h : H // orderOf h = Nat.card H} :=
    { toFun := fun g =>
        let h : H := ⟨g.val, Subgroup.zpowers_le.mp (le_of_eq g.property)⟩
        ⟨h, (hgen h).mp g.property⟩
      invFun := fun h => ⟨h.val.val, (hgen h.val).mpr h.property⟩
      left_inv := by
        intro g
        rfl
      right_inv := by
        intro h
        rfl }
  rw [Nat.card_congr e]
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using
    (IsCyclic.card_orderOf_eq_totient (α := H) (d := Fintype.card H)
      (dvd_refl (Fintype.card H)))

set_option maxHeartbeats 1600000 in
lemma sub_partition (H : Subgroup G) (S : Finset (Subgroup G))
    (hs : ∀ J, J ∈ S ↔ J < H) :
    Nat.card H = (∑ J ∈ S, Nat.card {g : G // Subgroup.zpowers g = J}) +
      Nat.card {g : G // Subgroup.zpowers g = H} := by
  classical
  letI : Fintype G := Fintype.ofFinite G
  let T : Finset (Subgroup G) := insert H S
  have hnot : H ∉ S := by
    intro h
    exact (lt_irrefl H) ((hs H).mp h)
  have hT (J : Subgroup G) : J ∈ T ↔ J ≤ H := by
    change J ∈ insert H S ↔ J ≤ H
    rw [Finset.mem_insert, hs J]
    constructor
    · rintro (rfl | h)
      · exact le_rfl
      · exact le_of_lt h
    · intro h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact Or.inr hlt
      · exact Or.inl heq
  let F : Subgroup G → Type _ := fun J =>
    {g : G // Subgroup.zpowers g = J}
  let e : H ≃ (Σ J : ↥T, F J.val) :=
    { toFun := fun h =>
        ⟨⟨Subgroup.zpowers (h : G),
          (hT _).mpr (Subgroup.zpowers_le.mpr h.property)⟩,
          ⟨h.val, rfl⟩⟩
      invFun := fun x =>
        ⟨x.2.val, Subgroup.zpowers_le.mp
          ((le_of_eq x.2.property).trans ((hT x.1.val).mp x.1.property))⟩
      left_inv := by
        intro h
        rfl
      right_inv := by
        rintro ⟨⟨J, hJ⟩, ⟨g, hg⟩⟩
        change Subgroup.zpowers g = J at hg
        subst J
        rfl }
  calc
    Nat.card H = Nat.card (Σ J : ↥T, F J.val) := Nat.card_congr e
    _ = ∑ J ∈ T, Nat.card (F J) := by
      dsimp [F]
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
      exact Finset.sum_attach T
        (fun J => Fintype.card {g : G // Subgroup.zpowers g = J})
    _ = (∑ J ∈ S, Nat.card {g : G // Subgroup.zpowers g = J}) +
        Nat.card {g : G // Subgroup.zpowers g = H} := by
      dsimp [T, F]
      rw [Finset.sum_insert hnot, Nat.add_comm]

end NumberField.CyclicCount

namespace NumberField.CyclicCount

open Filter Topology Finset
open scoped NumberField

set_option maxHeartbeats 1600000 in
private theorem primeDirichletSeries_union (K : Type*) [Field K] [NumberField K]
    {P Q : Set (Ideal (𝓞 K))} (hPQ : Disjoint P Q) {s : ℝ} (hs : 1 < s) :
    primeDirichletSeries K (P ∪ Q) s =
      primeDirichletSeries K P s + primeDirichletSeries K Q s := by
  classical
  let f : Ideal (𝓞 K) → ℝ := fun p => (Ideal.absNorm p : ℝ) ^ (-s)
  have h : Summable f := summable_inverse_absNorm_rpow K hs
  change (∑' p : {I : Ideal (𝓞 K) // I ∈ P ∪ Q}, f p) = (∑' p : P, f p) + (∑' p : Q, f p)
  simp_rw [_root_.tsum_subtype]
  rw [Set.indicator_union_of_disjoint hPQ, (h.indicator P).tsum_add (h.indicator Q)]
variable (K : Type*) [Field K] [NumberField K]

set_option maxHeartbeats 1600000 in
lemma density_diff {P Q : Set (Ideal (𝓞 K))} {a b : ℝ}
    (hs : Q ⊆ P)
    (ha : HasDirichletDensity K P a)
    (hb : HasDirichletDensity K Q b) :
    HasDirichletDensity K (P \ Q) (a - b) := by
  have hd : Disjoint (P \ Q) Q := by
    exact Set.disjoint_left.mpr (fun _ hp hq => hp.2 hq)
  have hu : (P \ Q) ∪ Q = P := by
    ext I
    constructor
    · rintro (hI | hI)
      · exact hI.1
      · exact hs hI
    · intro hI
      by_cases hq : I ∈ Q
      · exact Or.inr hq
      · exact Or.inl ⟨hI, hq⟩
  unfold HasDirichletDensity at ha hb ⊢
  apply (ha.sub hb).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have hs1 : 1 < s := hs'
  have he := primeDirichletSeries_union K hd hs1
  rw [hu] at he
  simp only [he, add_div, add_sub_cancel_right]

variable {G : Type*} [Group G] [Finite G]

set_option maxHeartbeats 1600000 in
private lemma density_fiber_finset
    (A : Set (Ideal (𝓞 K)))
    (hA : ∀ I ∈ A, I.IsMaximal)
    (f : Ideal (𝓞 K) → Subgroup G)
    (w : Subgroup G → ℝ)
    (h0 : HasDirichletDensity K ∅ 0)
    (S : Finset (Subgroup G))
    (hS : ∀ J ∈ S,
      HasDirichletDensity K {p | p ∈ A ∧ f p = J} (w J)) :
    HasDirichletDensity K {p | p ∈ A ∧ f p ∈ S}
      (∑ J ∈ S, w J) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using h0
  | @insert J S hJ ih =>
    have he : {p | p ∈ A ∧ f p ∈ insert J S} =
        {p | p ∈ A ∧ f p = J} ∪ {p | p ∈ A ∧ f p ∈ S} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_union, Finset.mem_insert]
      tauto
    have hd : Disjoint {p | p ∈ A ∧ f p = J}
        {p | p ∈ A ∧ f p ∈ S} := by
      apply Set.disjoint_left.mpr
      intro p hp hq
      exact hJ (hp.2 ▸ hq.2)
    have hfirst : HasDirichletDensity K
        {p | p ∈ A ∧ f p = J} (w J) :=
      hS J (Finset.mem_insert_self J S)
    have hrest : HasDirichletDensity K
        {p | p ∈ A ∧ f p ∈ S} (∑ L ∈ S, w L) :=
      ih (fun L hL => hS L (Finset.mem_insert_of_mem hL))
    rw [he, Finset.sum_insert hJ]
    exact hasDirichletDensity_union_of_disjoint K
      (fun I hI => hA I hI.1)
      (fun I hI => hA I hI.1)
      hd hfirst hrest

set_option maxHeartbeats 1600000 in
lemma exact_density
    (A : Set (Ideal (𝓞 K)))
    (hA : ∀ I ∈ A, I.IsMaximal)
    (f : Ideal (𝓞 K) → Subgroup G)
    (d : ℝ)
    (h : ∀ H : Subgroup G,
      HasDirichletDensity K {p | p ∈ A ∧ f p ≤ H}
        ((Nat.card H : ℝ) / d))
    (H : Subgroup G) :
    HasDirichletDensity K {p | p ∈ A ∧ f p = H}
      ((Nat.card {g : G // Subgroup.zpowers g = H} : ℝ) / d) := by
  classical
  letI := Fintype.ofFinite (Subgroup G)
  have h0 : HasDirichletDensity K ∅ 0 := by
    have hz := density_diff K (Set.Subset.rfl) (h ⊤) (h ⊤)
    simpa using hz
  let below (L : Subgroup G) : Finset (Subgroup G) :=
    Finset.univ.filter (fun J => J ≤ L)
  have hbelow (J L : Subgroup G) : J ∈ below L ↔ J ≤ L := by
    simp [below]
  have hdecr (J L : Subgroup G) (hJL : J < L) :
      (below J).card < (below L).card := by
    apply Finset.card_lt_card
    constructor
    · intro M hM
      exact (hbelow M L).mpr (((hbelow M J).mp hM).trans hJL.le)
    · intro hrev
      have hLL : L ∈ below L := (hbelow L L).mpr le_rfl
      exact hJL.not_ge ((hbelow L J).mp (hrev hLL))
  refine (measure (fun L : Subgroup G => (below L).card)).wf.induction (C := fun J => HasDirichletDensity K {p | p ∈ A ∧ f p = J} ((Nat.card {g : G // Subgroup.zpowers g = J} : ℝ) / d)) H ?_
  intro L ih
  let S : Finset (Subgroup G) :=
    Finset.univ.filter (fun J => J < L)
  have hS (J : Subgroup G) : J ∈ S ↔ J < L := by
    simp [S]
  let w (J : Subgroup G) : ℝ :=
    (Nat.card {g : G // Subgroup.zpowers g = J} : ℝ) / d
  have hfibers : ∀ J ∈ S,
      HasDirichletDensity K {p | p ∈ A ∧ f p = J} (w J) := by
    intro J hJ
    apply ih J
    exact hdecr J L ((hS J).mp hJ)
  have hsmall : HasDirichletDensity K
      {p | p ∈ A ∧ f p ∈ S} (∑ J ∈ S, w J) :=
    density_fiber_finset K A hA f w h0 S hfibers
  have hsub : {p | p ∈ A ∧ f p ∈ S} ⊆
      {p | p ∈ A ∧ f p ≤ L} := by
    intro p hp
    exact ⟨hp.1, ((hS (f p)).mp hp.2).le⟩
  have hdiff := density_diff K hsub (h L) hsmall
  have hset :
      {p | p ∈ A ∧ f p ≤ L} \ {p | p ∈ A ∧ f p ∈ S} =
      {p | p ∈ A ∧ f p = L} := by
    ext p
    change ((p ∈ A ∧ f p ≤ L) ∧ ¬(p ∈ A ∧ f p ∈ S)) ↔
      (p ∈ A ∧ f p = L)
    rw [hS (f p)]
    constructor
    · rintro ⟨⟨hp, hle⟩, hn⟩
      refine ⟨hp, ?_⟩
      by_contra hne
      exact hn ⟨hp, lt_of_le_of_ne hle hne⟩
    · rintro ⟨hp, heq⟩
      refine ⟨⟨hp, heq.le⟩, ?_⟩
      rintro ⟨_, hlt⟩
      exact hlt.ne heq
  have hc : (Nat.card L : ℝ) =
      (∑ J ∈ S, (Nat.card {g : G // Subgroup.zpowers g = J} : ℝ)) +
      (Nat.card {g : G // Subgroup.zpowers g = L} : ℝ) := by
    exact_mod_cast (sub_partition L S hS)
  have hweight :
      (Nat.card L : ℝ) / d - (∑ J ∈ S, w J) =
      (Nat.card {g : G // Subgroup.zpowers g = L} : ℝ) / d := by
    dsimp only [w]
    rw [hc, add_div, Finset.sum_div, add_sub_cancel_left]
  rw [hset, hweight] at hdiff
  exact hdiff

end NumberField.CyclicCount
