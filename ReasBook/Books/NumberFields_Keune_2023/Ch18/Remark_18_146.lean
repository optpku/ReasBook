/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Definition_18_131
public import Mathlib.GroupTheory.IndexNormal
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Tactic

@[expose] public noncomputable section
open scoped Pointwise ArithmeticFunction.Moebius
open Subgroup
namespace NumberField.PrimePairs
universe u
set_option backward.isDefEq.respectTransparency false
variable {G : Type u} [Group G] [Fintype G] {p q : ℕ}

lemma sub_gen (H : Subgroup G) (hp : p.Prime) (hH : Nat.card H = p)
    {x : G} (hx : x ≠ 1) (h : x ∈ H) : zpowers x = H := by
  have hi : zpowers x ≤ H := zpowers_le.mpr h
  have ht := card_dvd_of_le hi
  rw [hH] at ht
  apply eq_of_le_of_card_ge hi
  rw [hH]
  exact (((Nat.dvd_prime hp).mp ht).resolve_left fun e =>
    hx (orderOf_eq_one_iff.mp ((Nat.card_zpowers x).symm.trans e))).ge

lemma group_of_order (hp : p.Prime) (hd : p ∣ Nat.card G) :
    ∃ H : Subgroup G, Nat.card H = p := by
  letI : Fact p.Prime := ⟨hp⟩
  simpa only [pow_one] using Sylow.exists_subgroup_card_pow_prime (G:=G) p
    (n:=1) (by simpa using hd)

lemma cyclic_generator (H : Subgroup G) [IsCyclic H] :
    ∃ x : G, zpowers x = H := by
  obtain ⟨x,hx⟩ := IsCyclic.exists_ofOrder_eq_natCard (α:=H)
  refine ⟨x.1,eq_of_le_of_card_ge (zpowers_le.mpr x.2) ?_⟩
  rw [Nat.card_zpowers,orderOf_submonoid x,hx]

set_option maxHeartbeats 580000 in
lemma normal_large (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
    (hn : Nat.card G = p * q) (C : Subgroup G) (hC : Nat.card C = p) :
    C.Normal := by
  apply normal_of_index_eq_minFac_card
  have h := C.card_mul_index
  rw [hC,hn] at h
  rw [Nat.eq_of_mul_eq_mul_left hp.pos h,hn]
  have h0 := Nat.minFac_prime (show p*q ≠ 1 from by
    have := hp.two_le;have := hq.two_le;nlinarith)
  have hh := Nat.minFac_le_of_dvd hq.two_le (dvd_mul_left q p)
  rcases h0.dvd_mul.mp (Nat.minFac_dvd (p*q)) with u|u
  · have he := ((Nat.dvd_prime hp).mp u).resolve_left h0.ne_one
    omega
  · exact (((Nat.dvd_prime hq).mp u).resolve_left h0.ne_one).symm

set_option maxHeartbeats 580000 in
lemma outside (hp : p.Prime) (hq : q.Prime) (hn : Nat.card G = p * q)
    (ha : ¬ IsCyclic G) (C : Subgroup G) (hC : Nat.card C = p) [C.Normal]
    {g : G} (hg : g ∉ C) : orderOf g = q := by
  have h := C.card_mul_index
  rw [hC,hn,Subgroup.index_eq_card] at h
  have hqg := Nat.eq_of_mul_eq_mul_left hp.pos h
  have h1 : QuotientGroup.mk' C g ≠ 1 := mt (QuotientGroup.eq_one_iff g).mp hg
  have ht := orderOf_dvd_natCard (QuotientGroup.mk' C g)
  rw [hqg] at ht
  have hd := orderOf_map_dvd (QuotientGroup.mk' C) g
  rw [((Nat.dvd_prime hq).mp ht).resolve_left (mt orderOf_eq_one_iff.mp h1)] at hd
  obtain ⟨m,hm⟩ := hd
  have ht' := orderOf_dvd_natCard g
  rw [hm,hn,mul_comm p] at ht'
  rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mul_dvd_mul_left hq.pos ht') with rfl|he
  · simpa using hm
  · exact (ha (isCyclic_of_orderOf_eq_card g (by rw [hm,he,hn,mul_comm]))).elim

open scoped Classical in
def lines (C : Subgroup G) (q : ℕ) := Finset.univ.filter fun H : Subgroup G => H ≠ C ∧ Nat.card H = q
open scoped Classical in
lemma mem_lines {C H : Subgroup G} :
    H ∈ lines C q ↔ H ≠ C ∧ Nat.card H = q := by simp only [lines,Finset.mem_filter,Finset.mem_univ,true_and]

set_option maxHeartbeats 580000 in
lemma outside_iff (hp : p.Prime) (hq : q.Prime) {C H : Subgroup G} (hC : Nat.card C = p)
    (hH : H ∈ lines C q) (g : G) :
    g ∉ C ∧ zpowers g = H ↔ g ≠ 1 ∧ g ∈ H := by
  obtain ⟨ne,h⟩ := mem_lines.mp hH
  constructor
  · rintro ⟨hn,rfl⟩
    exact ⟨fun e => hn (e.symm ▸ C.one_mem),mem_zpowers _⟩
  · rintro ⟨hg,hm⟩
    have ht := sub_gen H hq h hg hm
    exact ⟨fun hc => ne (ht.symm.trans (sub_gen C hp hC hg hc)),ht⟩

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma lines_card (hp : p.Prime) (hq : q.Prime) (hn : Nat.card G = p * q)
    (ha : ¬ IsCyclic G) (C : Subgroup G) (hC : Nat.card C = p) [C.Normal] :
    (lines C q).card = p := by
  have hc (H : Subgroup G) :
      (Finset.univ.filter fun g => g ∈ H).card = Nat.card H := by
    rw [← Finset.card_subtype,Finset.subtype_univ,Finset.card_univ]
    exact Nat.card_eq_fintype_card.symm
  let T := Finset.univ.filter fun g => g ∉ C
  have hm : ∀ g ∈ T, zpowers g ∈ lines C q := by
    intro g hg
    have ht := (Finset.mem_filter.mp hg).2
    exact mem_lines.mpr ⟨fun e => ht (e ▸ mem_zpowers _),
      (Nat.card_zpowers g).trans (outside hp hq hn ha C hC ht)⟩
  have hs (H : Subgroup G) (hH : H ∈ lines C q) :
      (∑ _ ∈ T.filter (fun g => zpowers g = H), (1:ℕ)) = q-1 := by
    have he : T.filter (fun g => zpowers g = H) = (Finset.univ.filter fun g => g ∈ H).erase 1 := by
      ext g
      simpa only [T,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,true_and]
        using outside_iff hp hq hC hH g
    rw [he,Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem (by simp),
      hc,(mem_lines.mp hH).2]
  have hh := Finset.sum_fiberwise_of_maps_to hm (fun _ => (1:ℕ))
  rw [Finset.sum_congr rfl hs,Finset.sum_const,Finset.sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hh
  have ht : (Finset.univ.filter fun g => g ∈ C).card + T.card = Nat.card G := by
    rw [Nat.card_eq_fintype_card,← Finset.card_univ]
    exact Finset.card_filter_add_card_filter_not ..
  rw [hc,hC,hn] at ht
  apply Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hq.one_lt)
  rw [hh,Nat.mul_sub,mul_one]
  omega

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma cyclic_subgroups (hp : p.Prime) (hq : q.Prime) (hn : Nat.card G = p * q)
    (ha : ¬ IsCyclic G) (C : Subgroup G) (hC : Nat.card C = p) [C.Normal] :
    (Finset.univ.filter (fun H : Subgroup G => IsCyclic H)) =
      insert ⊥ (insert C (lines C q)) := by
  letI : Fact p.Prime := ⟨hp⟩
  letI : Fact q.Prime := ⟨hq⟩
  ext H
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,mem_lines]
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := cyclic_generator H
    by_cases hx : x = 1
    · exact .inl (by rw [hx,zpowers_one_eq_bot])
    right
    by_cases hc : x ∈ C
    · exact .inl (sub_gen C hp hC hx hc)
    · exact .inr ⟨fun e => hc (e ▸ mem_zpowers _),
        (Nat.card_zpowers x).trans (outside hp hq hn ha C hC hc)⟩
  · rintro (rfl|rfl|⟨_,h⟩)
    · infer_instance
    · exact isCyclic_of_prime_card hC
    · exact isCyclic_of_prime_card h

set_option maxHeartbeats 580000 in
open scoped Classical in
lemma coeff_pair (hp : p.Prime) (hq : q.Prime) (hle : q ≤ p)
    (hn : Nat.card G = p * q) (ha : ¬ IsCyclic G) : trivialNormCoeff G = -(p : ℤ) := by
  obtain ⟨C,hC⟩ := group_of_order (G:=G) hp (hn ▸ dvd_mul_right p q)
  letI : C.Normal := normal_large hp hq hle hn C hC
  have hc : C ≠ ⊥ := fun e => hp.ne_one (hC.symm.trans (e ▸ card_bot))
  have hb : (⊥ : Subgroup G) ∉ insert C (lines C q) := by
    rw [Finset.mem_insert,mem_lines,card_bot]
    exact fun h => h.elim (fun e => hc e.symm) (fun e => hq.ne_one e.2.symm)
  have h : C ∉ lines C q := fun e => (mem_lines.mp e).1 rfl
  unfold trivialNormCoeff
  rw [cyclic_subgroups hp hq hn ha C hC,Finset.sum_insert hb,Finset.sum_insert h,
    Finset.sum_congr rfl (fun H hm => congrArg (fun a => (μ a : ℤ)) (mem_lines.mp hm).2),
    Finset.sum_const,lines_card hp hq hn ha C hC,card_bot,hC,
    ArithmeticFunction.moebius_apply_prime hp,ArithmeticFunction.moebius_apply_prime hq]
  simp

end NumberField.PrimePairs
namespace NumberField
open PrimePairs

set_option maxHeartbeats 580000 in
/-- A noncyclic group of order pq is nonexceptional, including the case
p = q. -/
theorem nonexceptional_of_noncyclic_order_mul_primes
    (G : Type*) [Group G] [Fintype G] (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card G = p * q) (hG : ¬ IsCyclic G) :
    Nonexceptional G := by
  unfold Nonexceptional
  rcases le_total q p with h|h
  · rw [coeff_pair hp hq h hcard hG]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)
  · rw [coeff_pair hq hp h (hcard.trans (mul_comm _ _)) hG]
    exact neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hq.ne_zero)

set_option maxHeartbeats 580000 in
open scoped Classical in
/-- Every subgroup of order pq of a strongly exceptional group is cyclic. -/
theorem isCyclic_subgroup_of_order_mul_primes_of_stronglyExceptional
    {G : Type*} [Group G] [Fintype G] (hG : StronglyExceptional G)
    (H : Subgroup G) (p q : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hcard : Nat.card H = p * q) : IsCyclic H := by
  by_contra hc
  have hH : H ≠ ⊥ := by
    intro he
    rw [he,Subgroup.card_bot] at hcard
    have := hp.two_le
    have := hq.two_le
    nlinarith
  exact nonexceptional_of_noncyclic_order_mul_primes H p q hp hq hcard hc (hG H hH)

end NumberField
