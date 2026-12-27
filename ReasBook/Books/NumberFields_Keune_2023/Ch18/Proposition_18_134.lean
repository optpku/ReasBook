/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Definition_18_131
public import NumberFields_Keune_2023.Ch18.Proposition_18_145_Exceptional
public import Mathlib.GroupTheory.Sylow

/-! # Proposition 18.68 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

open scoped ArithmeticFunction.Moebius

/-- Among cyclic subgroups of a p-group only the trivial subgroup and subgroups
of order p have nonzero Möbius weight. -/
private theorem trivialNormCoeff_pGroup (G : Type*) [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (hG : IsPGroup p G) :
    trivialNormCoeff G = 1 - ((Finset.univ.filter
      (fun H : Subgroup G ↦ Nat.card H = p)).card : ℤ) := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  have hweight (H : Subgroup G) :
      (if IsCyclic H then (μ (Nat.card H) : ℤ) else 0) =
      (if H = ⊥ then 1 else 0) - (if Nat.card H = p then 1 else 0) := by
    by_cases hbot : H = ⊥
    · subst H
      rw [if_pos (show IsCyclic (⊥ : Subgroup G) from inferInstance)]
      simp [hp.ne_one.symm]
    by_cases hord : Nat.card H = p
    · rw [if_pos (isCyclic_of_prime_card hord), if_neg hbot, if_pos hord, hord,
        ArithmeticFunction.moebius_apply_prime hp]
      rfl
    rw [if_neg hbot, if_neg hord, sub_zero]
    obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp (hG.to_subgroup H)
    have hn₀ : n ≠ 0 := fun he ↦ hbot (H.eq_bot_of_card_eq (by simpa [he] using hn))
    have hn₁ : n ≠ 1 := fun he ↦ hord (by simpa [he] using hn)
    rw [hn, ArithmeticFunction.moebius_apply_prime_pow hp hn₀, if_neg hn₁, ite_self]
  unfold trivialNormCoeff
  rw [Finset.sum_filter]
  simp_rw [hweight]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  congr 1
  rw [← Finset.sum_filter]
  simp

theorem exceptional_pGroup_iff_unique_subgroup_of_order
    (G : Type*) [Group G] [Fintype G] [Nontrivial G]
    (p : ℕ) (hp : p.Prime) (hpGroup : IsPGroup p G) :
    Exceptional G ↔ ∃ H : Subgroup G, Nat.card H = p ∧ UniqueSubgroupOfOrder G p H := by
  classical
  unfold Exceptional
  rw [trivialNormCoeff_pGroup G p hp hpGroup]
  let S := Finset.univ.filter (fun H : Subgroup G ↦ Nat.card H = p)
  change 1 - (S.card : ℤ) = 0 ↔ _
  have hcard : 1 - (S.card : ℤ) = 0 ↔ S.card = 1 := by omega
  rw [hcard, Finset.card_eq_one_iff_existsUnique]
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, ExistsUnique,
    UniqueSubgroupOfOrder]

/-- An exceptional nontrivial finite p-group is strongly exceptional. -/
theorem stronglyExceptional_of_exceptional_pGroup
    (G : Type*) [Group G] [Fintype G] [Nontrivial G]
    (p : ℕ) (hp : p.Prime) (hpGroup : IsPGroup p G) (hG : Exceptional G) :
    StronglyExceptional G := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨U, _, hu⟩ := (exceptional_pGroup_iff_unique_subgroup_of_order G p hp hpGroup).mp hG
  intro K hK
  letI : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hK
  have hKp := hpGroup.to_subgroup K
  apply (exceptional_pGroup_iff_unique_subgroup_of_order K p hp hKp).mpr
  have hdiv : p ∣ Nat.card K := hKp.card_eq_or_dvd.resolve_left
    (fun he ↦ hK (K.eq_bot_of_card_eq he))
  obtain ⟨L, hL⟩ := Sylow.exists_subgroup_card_pow_prime (G := K) p
    (n := 1) (by simpa using hdiv)
  rw [pow_one] at hL
  refine ⟨L, hL, ?_⟩
  intro M hM
  have hcard (T : Subgroup K) : Nat.card (T.map K.subtype) = Nat.card T :=
    Nat.card_congr (T.equivMapOfInjective K.subtype K.subtype_injective).symm.toEquiv
  apply Subgroup.map_subtype_inj.mp
  exact (hu _ ((hcard M).trans hM)).trans (hu _ ((hcard L).trans hL)).symm

end NumberField
