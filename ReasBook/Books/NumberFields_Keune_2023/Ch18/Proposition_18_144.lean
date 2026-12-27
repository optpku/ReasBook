/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_143
public import NumberFields_Keune_2023.Ch18.Lemma_18_143_DSubgroup
public import NumberFields_Keune_2023.Ch18.Proposition_18_145_Exceptional

/-! # Proposition 18.75 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

theorem mem_dSubgroup_iff_unique_central_zpowers_of_prime_order
    {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (hp : p.Prime) (g : G) (hg : orderOf g = p) :
    g ∈ dSubgroup G ↔
      UniqueSubgroupOfOrder G p (Subgroup.zpowers g) ∧ g ∈ Subgroup.center G := by
  classical
  have eqle {A B : Subgroup G} (h : A ≤ B) (hc : Nat.card B ≤ Nat.card A) : A = B := by
    exact Subgroup.eq_of_le_of_card_ge h hc
  have gen (M : Subgroup G) (hM : IsMaximalCyclic M) : ∃ a : G, M = Subgroup.zpowers a := by
    have hc : IsCyclic M := hM.1
    have hex : ∃ a : M, ∀ y : M, y ∈ Subgroup.zpowers a := hc.1
    obtain ⟨a, ha⟩ := hex
    refine ⟨a.1, le_antisymm ?_ (Subgroup.zpowers_le.mpr a.property)⟩
    intro y hy
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (ha ⟨y, hy⟩)
    refine Subgroup.mem_zpowers_iff.mpr ⟨n, ?_⟩
    simpa using congrArg M.subtype hn
  have ord (a : G) (hd : p ∣ orderOf a) : orderOf (a ^ (orderOf a / p)) = p := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, Nat.div_mul_cancel hd, pow_orderOf_eq_one]
    · have hpos : 0 < orderOf a / p := Nat.div_pos (Nat.le_of_dvd (orderOf_pos a) hd) hp.pos
      apply Nat.dvd_of_mul_dvd_mul_left hpos
      rw [Nat.div_mul_cancel hd, orderOf_dvd_iff_pow_eq_one, pow_mul, pow_orderOf_eq_one]
  have inside (a y : G) (hd : p ∣ orderOf a) (hy : y ∈ Subgroup.zpowers a)
      (hyo : orderOf y ∣ p) : Subgroup.zpowers y ≤ Subgroup.zpowers (a ^ (orderOf a / p)) := by
    obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff a (Subgroup.zpowers y)).mp (Subgroup.zpowers_le.mpr hy)
    have hn' : orderOf (a ^ n) ∣ p := by
      rwa [← Nat.card_zpowers, ← hn, Nat.card_zpowers]
    have hdiv : orderOf a ∣ n * p := by
      rw [orderOf_dvd_iff_pow_eq_one, pow_mul, ← orderOf_dvd_iff_pow_eq_one]
      exact hn'
    have hk : orderOf a / p ∣ n := by
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_comm p (orderOf a / p), Nat.div_mul_cancel hd, Nat.mul_comm p n]
      exact hdiv
    obtain ⟨k, hk⟩ := hk
    rw [hn, hk, pow_mul]
    exact (Subgroup.le_zpowers_iff _ _).mpr ⟨k, rfl⟩
  have huiff : UniqueSubgroupOfOrder G p (Subgroup.zpowers g) ↔
      ∀ J : Subgroup G, Nat.card J = p → J = Subgroup.zpowers g := by
    exact Iff.rfl
  rw [huiff]
  constructor
  · intro hd
    have hc : g ∈ Subgroup.center G := dSubgroup_le_center hd
    refine ⟨?_, hc⟩
    rw [mem_dSubgroup_iff] at hd
    intro J hJ
    apply eqle
    · intro x hx
      have hxo : orderOf x ∣ p := by
        let y : J := ⟨x, hx⟩
        change orderOf (J.subtype y) ∣ p
        rw [orderOf_injective J.subtype J.subtype_injective y, ← hJ]
        exact orderOf_dvd_natCard y
      obtain ⟨M, hM, hle⟩ := exists_isMaximalCyclic_le x
      have hgm : g ∈ M := hd M hM
      obtain ⟨a, rfl⟩ := gen M hM
      have hxa : x ∈ Subgroup.zpowers a := hle (Subgroup.mem_zpowers x)
      obtain ⟨n, hn⟩ := (Subgroup.le_zpowers_iff a (Subgroup.zpowers g)).mp (Subgroup.zpowers_le.mpr hgm)
      have hno : orderOf (a ^ n) = p := by
        rw [← Nat.card_zpowers, ← hn, Nat.card_zpowers, hg]
      have hpa : p ∣ orderOf a := by
        rw [← hno, orderOf_dvd_iff_pow_eq_one, ← pow_mul, Nat.mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      have he : Subgroup.zpowers g = Subgroup.zpowers (a ^ (orderOf a / p)) := by
        apply eqle (inside a g hpa hgm (dvd_of_eq hg))
        rw [Nat.card_zpowers, Nat.card_zpowers, ord a hpa, hg]
      rw [he]
      exact inside a x hpa hxa hxo (Subgroup.mem_zpowers x)
    · rw [Nat.card_zpowers, hg, hJ]
  · rintro ⟨hu, hc⟩
    rw [mem_dSubgroup_iff]
    intro M hM
    obtain ⟨a, rfl⟩ := gen M hM
    by_cases hpa : p ∣ orderOf a
    · have he := hu (Subgroup.zpowers (a ^ (orderOf a / p))) (by rw [Nat.card_zpowers, ord a hpa])
      have hle : Subgroup.zpowers g ≤ Subgroup.zpowers a := by
        rw [← he]
        exact (Subgroup.le_zpowers_iff a _).mpr ⟨orderOf a / p, rfl⟩
      exact hle (Subgroup.mem_zpowers g)
    · have hcop : Nat.Coprime (orderOf a) p := (hp.coprime_iff_not_dvd.mpr hpa).symm
      have he : Subgroup.zpowers (a ^ p) = Subgroup.zpowers a := by
        apply eqle ((Subgroup.le_zpowers_iff a _).mpr ⟨p, rfl⟩)
        rw [Nat.card_zpowers, Nat.card_zpowers]
        apply Nat.le_of_dvd (orderOf_pos _)
        apply hcop.dvd_of_dvd_mul_left
        rw [orderOf_dvd_iff_pow_eq_one, pow_mul, pow_orderOf_eq_one]
      have hcomm : Commute a g := (Subgroup.mem_center_iff.mp hc) a
      have hpow : (a * g) ^ p = a ^ p := by
        rw [hcomm.mul_pow, ← hg, pow_orderOf_eq_one, mul_one]
      have hle : Subgroup.zpowers a ≤ Subgroup.zpowers (a * g) := by
        rw [← he, ← hpow]
        exact (Subgroup.le_zpowers_iff (a * g) _).mpr ⟨p, rfl⟩
      have hback : Subgroup.zpowers (a * g) ≤ Subgroup.zpowers a := by
        exact hM.le_of_le_of_isCyclic hle (Subgroup.isCyclic_zpowers _)
      have hag : a * g ∈ Subgroup.zpowers a := hback (Subgroup.mem_zpowers (a * g))
      simpa using (Subgroup.zpowers a).mul_mem ((Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers a)) hag

end NumberField
