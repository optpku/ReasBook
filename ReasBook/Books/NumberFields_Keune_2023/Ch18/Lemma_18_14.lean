/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_13
public import NumberFields_Keune_2023.Ch18.Proposition_18_15_NormBasis

/-! # Lemma 18.4 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

theorem cyclicSubgroupSum_comp_moebiusSubgroupSum (G : Type u) [Group G] [Fintype G] :
    (cyclicSubgroupSum G).comp (moebiusSubgroupSum G) =
      AddMonoidHom.id (FreeAbelianGroup (CyclicSubgroup G)) := by
  classical
  refine FreeAbelianGroup.lift_ext _ _ ?_
  intro H
  change cyclicSubgroupSum G (moebiusSubgroupSum G (FreeAbelianGroup.of H)) = FreeAbelianGroup.of H
  apply (FreeAbelianGroup.equivFinsupp _).injective
  apply Finsupp.ext
  intro S
  let c : FreeAbelianGroup (CyclicSubgroup G) →+ ℤ :=
    { toFun := fun z => (FreeAbelianGroup.equivFinsupp (CyclicSubgroup G) z) S
      map_zero' := by simp only [map_zero, Finsupp.zero_apply]
      map_add' := by intro x y; simp only [map_add, Finsupp.add_apply] }
  have co (T : CyclicSubgroup G) : c (FreeAbelianGroup.of T) = if T = S then 1 else 0 := by
    trans (Finsupp.single T (1 : ℤ)) S
    · exact congrArg (fun f : CyclicSubgroup G →₀ ℤ => f S) (FreeAbelianGroup.toFinsupp_of T)
    · simp [Finsupp.single_apply, eq_comm]
  have pc (U : CyclicSubgroup G) :
      c (cyclicSubgroupSum G (FreeAbelianGroup.of U)) = if S.1 ≤ U.1 then 1 else 0 := by
    unfold cyclicSubgroupSum
    rw [FreeAbelianGroup.lift_apply_of, map_sum]
    by_cases h : S.1 ≤ U.1
    · rw [if_pos h, Finset.sum_eq_single S]
      · rw [co, if_pos rfl]
      · intro T _ hne
        rw [co, if_neg hne]
      · intro hn
        exact (hn (Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h⟩)).elim
    · rw [if_neg h]
      refine Finset.sum_eq_zero ?_
      intro T hT
      have hne : T ≠ S := by
        intro e
        subst T
        exact h (Finset.mem_filter.mp hT).2
      rw [co, if_neg hne]
  change c (cyclicSubgroupSum G (moebiusSubgroupSum G (FreeAbelianGroup.of H))) = c (FreeAbelianGroup.of H)
  rw [co]
  unfold moebiusSubgroupSum
  rw [FreeAbelianGroup.lift_apply_of, map_sum, map_sum]
  let A : Finset (Subgroup G) := (cyclicSubgroups G).filter (fun J => J ≤ H.1)
  trans ∑ J ∈ A, if S.1 ≤ J then ArithmeticFunction.moebius (J.relIndex H.1) else 0
  · refine Finset.sum_congr rfl ?_
    intro J hJ
    have hj : J ∈ cyclicSubgroups G := (Finset.mem_filter.mp hJ).1
    simp only [map_zsmul]
    have hpc := pc (⟨J, hj⟩ : CyclicSubgroup G)
    change c (cyclicSubgroupSum G (FreeAbelianGroup.of J)) = _ at hpc
    rw [hpc]
    by_cases hs : S.1 ≤ J <;> simp [hs]
  by_cases hSH : S.1 ≤ H.1
  case neg =>
    have hne : H ≠ S := by
      intro e
      subst H
      exact hSH le_rfl
    rw [if_neg hne]
    refine Finset.sum_eq_zero ?_
    intro J hJ
    exact if_neg (fun hs => hSH (hs.trans (Finset.mem_filter.mp hJ).2))
  rw [← Finset.sum_filter]
  haveI hcyc : IsCyclic H.1 := by
    have hm := H.property
    unfold cyclicSubgroups at hm
    exact (Finset.mem_filter.mp hm).2
  obtain ⟨g, hg⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq_top H.1).mp hcyc
  have hgm : g ∈ H.1 := by
    rw [← hg]
    exact Subgroup.mem_zpowers g
  have horder : Nat.card H.1 = orderOf g := by
    rw [← hg, Nat.card_zpowers]
  have cardRel (J : Subgroup G) (hJ : J ≤ H.1) :
      J.relIndex H.1 * Nat.card J = Nat.card H.1 := by
    have h := (J.subgroupOf H.1).index_mul_card
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hJ).toEquiv] at h
    exact h
  have relDvd (J : Subgroup G) (hJ : J ≤ H.1) : J.relIndex H.1 ∣ Nat.card H.1 :=
    ⟨Nat.card J, (cardRel J hJ).symm⟩
  have relPos (J : Subgroup G) (hJ : J ≤ H.1) : 0 < J.relIndex H.1 :=
    Nat.pos_of_dvd_of_pos (relDvd J hJ) Nat.card_pos
  have cardPow (d : ℕ) (hd : d ∣ Nat.card H.1) :
      d * Nat.card (Subgroup.zpowers (g ^ d)) = Nat.card H.1 := by
    have hd0 : d ≠ 0 := (Nat.pos_of_dvd_of_pos hd Nat.card_pos).ne'
    rw [horder] at hd
    rw [Nat.card_zpowers, horder]
    rw [orderOf_pow_of_dvd hd0 hd]
    rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  have eqPow (J : Subgroup G) (hJ : J ≤ H.1) :
      J = Subgroup.zpowers (g ^ J.relIndex H.1) := by
    haveI : (J.subgroupOf H.1).Normal := by
      apply Subgroup.normal_of_isMulCommutative
    have hp : g ^ J.relIndex H.1 ∈ J := by
      exact Subgroup.pow_index_mem (J.subgroupOf H.1) (⟨g, hgm⟩ : H.1)
    have hle : Subgroup.zpowers (g ^ J.relIndex H.1) ≤ J := by
      rw [Subgroup.zpowers_le]
      exact hp
    have he : Nat.card (Subgroup.zpowers (g ^ J.relIndex H.1)) = Nat.card J := by
      apply Nat.eq_of_mul_eq_mul_left (relPos J hJ)
      exact (cardPow _ (relDvd J hJ)).trans (cardRel J hJ).symm
    exact (Subgroup.eq_of_le_of_card_ge hle he.ge).symm
  have bounds (J : Subgroup G) (hJ : J ∈ A.filter (fun K => S.1 ≤ K)) :
      S.1 ≤ J ∧ J ≤ H.1 := by
    obtain ⟨ha, hs⟩ := Finset.mem_filter.mp hJ
    exact ⟨hs, (Finset.mem_filter.mp ha).2⟩
  trans ∑ d ∈ (S.1.relIndex H.1).divisors, ArithmeticFunction.moebius d
  · refine Finset.sum_bij (fun J _ => J.relIndex H.1) ?_ ?_ ?_ ?_
    · intro J hJ
      obtain ⟨hs, hh⟩ := bounds J hJ
      refine Nat.mem_divisors.mpr ⟨?_, (relPos S.1 hSH).ne'⟩
      refine ⟨S.1.relIndex J, ?_⟩
      rw [Nat.mul_comm, Subgroup.relIndex_mul_relIndex S.1 J H.1 hs hh]
    · intro J hJ K hK he
      change J.relIndex H.1 = K.relIndex H.1 at he
      rw [eqPow J (bounds J hJ).2, he, ← eqPow K (bounds K hK).2]
    · intro d hd
      have hds : d ∣ S.1.relIndex H.1 := (Nat.mem_divisors.mp hd).1
      have hdh : d ∣ Nat.card H.1 := hds.trans (relDvd S.1 hSH)
      let J := Subgroup.zpowers (g ^ d)
      have hJH : J ≤ H.1 := by
        unfold J
        rw [Subgroup.zpowers_le]
        exact H.1.pow_mem hgm d
      have hSJ : S.1 ≤ J := by
        refine (eqPow S.1 hSH).le.trans ?_
        rw [Subgroup.zpowers_le]
        obtain ⟨k, hk⟩ := hds
        rw [hk, pow_mul]
        exact J.pow_mem (Subgroup.mem_zpowers (g ^ d)) k
      have hc : IsCyclic J :=
        (Subgroup.isCyclic_iff_exists_zpowers_eq_top J).mpr ⟨g ^ d, rfl⟩
      have hm : J ∈ cyclicSubgroups G := by
        unfold cyclicSubgroups
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩
      refine ⟨J, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm, hJH⟩, hSJ⟩, ?_⟩
      apply Nat.eq_of_mul_eq_mul_right (show 0 < Nat.card J from Nat.card_pos)
      exact (cardRel J hJH).trans (cardPow d hdh).symm
    · intro J _
      rfl
  · rw [← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    have hi : S.1.relIndex H.1 = 1 ↔ H = S := by
      rw [Subgroup.relIndex_eq_one]
      constructor
      · intro h
        exact Subtype.ext (le_antisymm h hSH)
      · intro h
        subst H
        exact le_rfl
    simp only [hi]

theorem cyclicSubgroupSum_moebiusSubgroupSum_apply (G : Type u) [Group G] [Fintype G]
    (x : FreeAbelianGroup (CyclicSubgroup G)) :
    cyclicSubgroupSum G (moebiusSubgroupSum G x) = x := by
  exact DFunLike.congr_fun (cyclicSubgroupSum_comp_moebiusSubgroupSum G) x

theorem cyclicSubgroupSum_moebiusSubgroupSum_of (G : Type u) [Group G] [Fintype G]
    (H : CyclicSubgroup G) :
    cyclicSubgroupSum G (moebiusSubgroupSum G (FreeAbelianGroup.of H)) =
      FreeAbelianGroup.of H := by
  exact DFunLike.congr_fun (cyclicSubgroupSum_comp_moebiusSubgroupSum G) (FreeAbelianGroup.of H)

end NumberField
